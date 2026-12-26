//! `kaochbuan test --watch`.
use std::{
    collections::HashSet,
    ffi::CString,
    fs::File,
    io::{Read, Seek, Write},
    os::{
        fd::{AsRawFd, FromRawFd, OwnedFd},
        unix::process::CommandExt,
    },
    sync::atomic::{AtomicBool, Ordering::Relaxed},
    time::{Duration, Instant},
};

use anyhow::Context;
use hir::Crate;
use hir_def::FunctionId;
use ide_db::RootDatabase;
use kaochbuan::{Machine, depend::Delta, harness, project::Front, reload::Edit};

use super::{FAILED, Target, collect, entry, execute, settle_in};
use crate::{Options, Reloader, Shared};

/// Exit code of the process of a target that cannot go on.
const AGAIN: i32 = 113;
/// Between two looks at the sources while tests run.
const TICK: Duration = Duration::from_millis(3);

/// Work done at a time between two looks at the sources.
const STEP: Duration = Duration::from_millis(50);

/// This process follows a target.
static FOLLOWS: AtomicBool = AtomicBool::new(false);
/// Asks for a new start of all the targets. Elsewhere than in the process of a target, no effect.
pub fn again(why: &str) {
    if FOLLOWS.load(Relaxed) {
        eprintln!("[kaochbuan] restarting: {why}");
        std::process::exit(AGAIN);
    }
}

fn error() -> anyhow::Error {
    std::io::Error::last_os_error().into()
}
fn scratch() -> anyhow::Result<File> {
    match unsafe { libc::memfd_create(c"kaochbuan".as_ptr(), libc::MFD_CLOEXEC) } {
        -1 => Err(error()),
        f => Ok(unsafe { File::from_raw_fd(f) }),
    }
}

/// Starts a process for each target, and waits for them. They run their tests one after the other.
pub fn all(o: &Options, mut front: Front, targets: Vec<(Target, Crate)>) -> anyhow::Result<i32> {
    let turn = scratch()?;
    let mut pids = vec![];
    for (t, k) in &targets {
        match unsafe { libc::fork() } {
            0 => {
                die_with_parent();
                FOLLOWS.store(true, Relaxed);
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| follow(o, front, *k, t, &turn)));
                if let Ok(Err(e)) = r {
                    eprintln!("Error: {}: {e:?}", t.title());
                }
                std::process::exit(FAILED)
            }
            -1 => return Err(error()),
            pid => pids.push(pid),
        }
    }
    // Their copy is enough.
    front = Front::default();
    drop(front);
    while !pids.is_empty() {
        let mut st = 0;
        let pid = unsafe { libc::waitpid(-1, &mut st, 0) };
        pids.retain(|p| *p != pid);
        if libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == AGAIN {
            for p in &pids {
                unsafe {
                    libc::kill(*p, libc::SIGKILL);
                }
            }
            return Err(std::process::Command::new(std::env::current_exe()?).args(std::env::args_os().skip(1)).exec())
                .context("cannot restart");
        }
    }
    Ok(FAILED)
}
fn die_with_parent() {
    unsafe {
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
    }
}

/// The right to run tests, and to write: a lock on a file, that the end of the process gives back.
struct Turn<'a>(&'a File);
impl Turn<'_> {
    fn set(&self, kind: i32) -> bool {
        let l = libc::flock { l_type: kind as _, l_whence: 0, l_start: 0, l_len: 0, l_pid: 0 };
        unsafe { libc::fcntl(self.0.as_raw_fd(), libc::F_SETLK, &l) == 0 }
    }
    fn take(&self) -> bool {
        self.set(libc::F_WRLCK)
    }
    fn give(&self) {
        self.set(libc::F_UNLCK);
    }
}

/// Tests that run, in a process of their own.
struct Run {
    pid: libc::pid_t,
    end: OwnedFd,
    /// What it had to translate or compile.
    used: File,
}
/// Functions that a run used, and those that became machine code. A run leaves nothing of its own work: with this, the
/// process of the target does it again once and for all.
struct Needs {
    used: HashSet<u64>,
    hot: HashSet<u64>,
}
enum End {
    Running,
    /// Its exit code, and what this process does not have yet.
    Code(i32, Option<Needs>),
    Signal(i32),
}
impl Run {
    fn start(vm: &'static Machine<'static>, main: FunctionId, args: &[CString]) -> anyhow::Result<Run> {
        let mut used = scratch()?;
        kaochbuan::settle();
        match unsafe { libc::fork() } {
            0 => {
                die_with_parent();
                FOLLOWS.store(false, Relaxed);
                struct Vm(&'static Machine<'static>);
                unsafe impl Send for Vm {}
                let (vm, args, before) = (Vm(vm), args.to_vec(), vm.work());
                // A fresh stack.
                let r = kaochbuan::deep_thread("main").spawn(move || {
                    let vm = vm;
                    let code = execute(vm.0, main, &args).unwrap_or_else(|e| {
                        eprintln!("Error: {e:?}");
                        FAILED
                    });
                    if vm.0.work() != before {
                        let (all, hot) = (vm.0.used(), vm.0.hot());
                        let n = [all.len() as u64];
                        let all: Vec<u8> = n.iter().chain(&all).chain(&hot).flat_map(|n| n.to_ne_bytes()).collect();
                        let _ = used.write_all(&all);
                    }
                    code
                });
                std::process::exit(r.ok().and_then(|t| t.join().ok()).unwrap_or(FAILED))
            }
            -1 => Err(error()),
            pid => match unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) as i32 } {
                -1 => Err(error()),
                f => Ok(Run { pid, end: unsafe { OwnedFd::from_raw_fd(f) }, used }),
            },
        }
    }
    /// Waits for a moment.
    fn look(&mut self) -> End {
        let mut p = libc::pollfd { fd: self.end.as_raw_fd(), events: libc::POLLIN, revents: 0 };
        if unsafe { libc::poll(&mut p, 1, TICK.as_millis() as i32) } <= 0 {
            return End::Running;
        }
        let st = self.reap();
        if libc::WIFSIGNALED(st) {
            return End::Signal(libc::WTERMSIG(st));
        }
        let mut b = vec![];
        let _ = self.used.rewind();
        let _ = self.used.read_to_end(&mut b);
        let all: Vec<u64> = b.as_chunks().0.iter().map(|b| u64::from_ne_bytes(*b)).collect();
        let needs = all
            .split_first()
            .and_then(|(n, all)| all.split_at_checked(*n as usize))
            .map(|(used, hot)| Needs { used: used.iter().copied().collect(), hot: hot.iter().copied().collect() });
        End::Code(libc::WEXITSTATUS(st), needs)
    }
    fn reap(&self) -> i32 {
        let mut st = 0;
        while unsafe { libc::waitpid(self.pid, &mut st, 0) } < 0 {}
        st
    }
    fn stop(self) {
        unsafe {
            libc::kill(self.pid, libc::SIGKILL);
        }
        self.reap();
    }
}

/// What a modification does to the tests of a target.
enum Effect {
    /// Nothing to do: a file that no `mod` reaches, or that is only half written.
    None,
    /// They do not use what changed.
    Unused,
    Changed,
}

struct Follower<'a> {
    o: &'a Options,
    t: &'a Target,
    k: Crate,
    front: *mut Front,
    vm: *mut Machine<'static>,
    /// Root file of the crate, its text without the harness, and the tests of the harness.
    root: (vfs::FileId, String),
    tests: Vec<String>,
    /// The target has its own `main`.
    own: bool,
    main: Option<FunctionId>,
    /// The machine has all that the last run used.
    whole: bool,
}
impl Follower<'_> {
    fn front(&self) -> &'static mut Front {
        unsafe { &mut *self.front }
    }
    fn db(&self) -> &'static RootDatabase {
        unsafe { &(*self.front).db }
    }
    fn vm(&self) -> &'static Machine<'static> {
        unsafe { &*self.vm }
    }
    fn change(&mut self, r: &mut Reloader<'_>, seen: Instant) -> Effect {
        let db = self.db();
        let mut edits = r.edits();
        // A file written again as it was.
        edits.retain(|e| {
            use base_db::SourceDatabase;
            let old = if e.file == self.root.0 { &self.root.1 } else { &**db.file_text(e.file).text(db) };
            e.new.is_some() || e.text.as_deref() != Some(old)
        });
        if edits.is_empty() {
            return Effect::None;
        }
        for e in &mut edits {
            if e.file == self.root.0 {
                self.root.1 = e.text.take().unwrap_or_default();
                e.text = Some(if self.own {
                    self.root.1.clone()
                } else {
                    harness::with(&self.root.1, &super::harness(&self.tests))
                });
            }
            if let Some((_, near)) = &e.new {
                self.front().adopt(e.file, *near);
            }
        }
        let files: Vec<_> = edits.iter().map(|e| e.file).collect();
        let mut touched = self.front().crates_of(&files);
        let mut report = r.apply(&edits);
        touched.extend(self.front().crates_of(&files));
        if !touched.contains(&self.k.into()) && self.front().without(&touched).contains(&self.k.into()) {
            return Effect::None;
        }
        // The harness names each test: it follows the list.
        let mut listed = false;
        if !self.own {
            let tests = hir::attach_db(db, || collect(db, self.k));
            if tests != self.tests {
                listed = true;
                self.tests = tests;
                let text = Some(harness::with(&self.root.1, &super::harness(&self.tests)));
                let edit = [Edit { file: self.root.0, text, new: None }];
                if report.restart.is_some() {
                    // The machine no longer follows: `switch` will compare everything.
                    unsafe { self.vm().apply(&raw mut (*self.front).db, &edit) }
                } else {
                    let more = r.apply(&edit);
                    report.restart = more.restart;
                    report.statics |= more.statics;
                    report.wide |= more.wide;
                    report.broken = more.broken;
                }
            }
        }
        let mut how = String::new();
        if report.restart.is_some() || report.statics {
            // No test is running in this process: nothing of the old version has to survive.
            let why = report.restart.take().unwrap_or_else(|| "a static changed".into());
            let kept = self.front().without(&touched);
            let sources = self.front().sources();
            let (kept, had) = hir::attach_db(db, || unsafe {
                (*self.vm).switch(&self.o.project, self.k.into(), &sources, &kept, &Delta::default())
            });
            how = format!(", {why}: {kept} functions kept of {had}");
            self.whole = false;
            listed = true;
        }
        self.main = hir::attach_db(db, || entry(db, self.k, self.t, !self.own));
        if report.idle && !listed {
            for w in &report.warnings {
                eprintln!("[kaochbuan] {w}");
            }
            return Effect::None;
        }
        if self.whole && !listed && !report.wide && report.changed.is_empty() {
            return Effect::Unused;
        }
        if !self.o.quiet {
            let what =
                if report.changed.is_empty() { String::new() } else { format!(": {}", report.changed.join(", ")) };
            eprintln!("[kaochbuan] reloaded in {:.1?}{how}{what}", seen.elapsed());
        }
        for (f, m) in &report.broken {
            eprintln!("[kaochbuan] {f} cannot be translated and will panic: {m}");
        }
        Effect::Changed
    }
    /// Reloads a source, then puts it back: what the first modification would have to compute is ready.
    fn rehearse(&self) {
        use base_db::SourceDatabase;
        let db = unsafe { &raw mut (*self.front).db };
        let text = self.db().file_text(self.root.0).text(self.db()).to_string();
        for t in [format!("{text}\n"), text] {
            unsafe {
                self.vm().reload(db, &[Edit { file: self.root.0, text: Some(t), new: None }]);
                self.vm().tidy(db);
            }
        }
    }
}

/// In the process of this target: runs its tests, again after each modification that they can see. Only returns an error.
fn follow(o: &Options, front: Front, k: Crate, t: &Target, turn: &File) -> anyhow::Result<()> {
    settle_in(&front.db, k, t)?;
    let front = Box::into_raw(Box::new(front));
    // Nothing else refers to the database yet.
    let db = unsafe { &mut (*front).db };
    harness::enable(db, k.into());
    let tests = hir::attach_db(&*db, || collect(db, k));
    let own = tests.is_empty() && hir::attach_db(&*db, || entry(db, k, t, false)).is_some();
    let text = if own { String::new() } else { super::harness(&tests) };
    let root = harness::append(db, k.into(), &text);
    // From now on, it changes only through the machine, which never runs anything here.
    let db: *mut RootDatabase = db;
    let shared: &'static RootDatabase = unsafe { &*db };
    let vm = Box::into_raw(Machine::new(shared, k.into()).with_libs(&o.project).live());
    let main = hir::attach_db(shared, || entry(shared, k, t, !own));
    let mut f = Follower { o, t, k, front, vm, root, tests, own, main, whole: false };
    let both = Shared(vm, db);
    let workspace = std::fs::canonicalize(&f.front().workspace)?;
    let first = main.context("the tests cannot be found again")?;
    let mut sources = Reloader::new(&workspace, &both, unsafe { &mut (*front).vfs }, first)?;
    let args = crate::argv(t.name.clone(), o)?;
    let turn = Turn(turn);

    // Since when the tests have to run, their process, and what remains to translate for the next one.
    let (mut due, mut running) = (Some(Instant::now()), None::<Run>);
    let (mut missing, mut tried, mut rehearsed) = (None::<Needs>, HashSet::new(), false);
    loop {
        if (f.tests.is_empty() && !own || f.main.is_none()) && due.take().is_some() && !o.quiet {
            eprintln!("[kaochbuan] {}: no test; waiting for a change", t.title());
        }
        if let (Some(_), None, Some(main)) = (due, &running, f.main)
            && turn.take()
        {
            if !o.quiet {
                eprintln!("[kaochbuan] {}", t.title());
            }
            running = Some(Run::start(f.vm(), main, &args)?);
        }
        let end = running.as_mut().map_or(End::Running, Run::look);
        if !matches!(end, End::Running) {
            running = None;
            let since = due.take().map_or_default(|d| d.elapsed());
            let said = match end {
                End::Code(c, needs) => {
                    f.whole = needs.is_none();
                    if needs.is_some() {
                        (missing, tried) = (needs, HashSet::new());
                    }
                    if c == 0 { "ok".to_owned() } else { "failed".to_owned() }
                }
                End::Signal(s) => {
                    f.whole = false;
                    format!("stopped by signal {s}")
                }
                End::Running => unreachable!(),
            };
            if !o.quiet {
                eprintln!("[kaochbuan] {}: {said}, in {since:.1?}; waiting for a change", t.title());
            }
            turn.give();
        }
        let busy = running.is_some() || missing.is_some();
        let within = if busy { Some(Duration::ZERO) } else { due.map(|_| TICK) };
        if let Some(seen) = sources.wait(within) {
            match f.change(&mut sources, seen) {
                Effect::None => {}
                Effect::Unused if due.is_none() => {
                    if !o.quiet {
                        eprintln!("[kaochbuan] {}: not run again, they do not use what changed", t.title());
                    }
                }
                Effect::Unused => {}
                Effect::Changed => {
                    if let Some(r) = running.take() {
                        r.stop();
                        f.whole = false;
                        turn.give();
                    }
                    due = Some(seen);
                }
            }
        } else if running.is_none()
            && due.is_none()
            && let (Some(needs), Some(main)) = (&missing, f.main)
            && f.vm().prepare(main, STEP, &needs.used, &mut tried)
            && f.vm().heat(&needs.hot, STEP)
            // The compilation can reach functions that the first pass did not see.
            && f.vm().prepare(main, STEP, &needs.used, &mut tried)
        {
            let have: HashSet<u64> = f.vm().used().into_iter().collect();
            f.whole = needs.used.is_subset(&have);
            missing = None;
            if !std::mem::replace(&mut rehearsed, true) {
                f.rehearse();
            }
        }
    }
}
