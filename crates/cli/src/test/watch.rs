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

use anyhow::{Context, bail};
use hir::Crate;
use hir_def::FunctionId;
use ide_db::RootDatabase;
use kaochbuan::{Machine, depend::Delta, harness, project::Front, reload::Edit};

use super::{FAILED, Loaded, Needs, Target, collect, entry, for_harness, fresh, profile, room, settle_in};
use crate::{Options, Reloader, Shared};

/// Exit code of the process of a target that cannot go on.
const AGAIN: i32 = 113;
/// Memory that the process of a target ends up having for itself, in bytes.
const EACH: u64 = 400 << 20;
/// Memory that must remain besides. Less than what a run of a workspace leaves: `--watch` can start while there is one.
const SPARE: u64 = 1 << 30;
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
pub(super) fn all(o: &Options, loaded: Loaded, targets: Vec<(Target, Crate)>) -> anyhow::Result<i32> {
    if targets.len() > 1 && !room(targets.len() as u64 * EACH + SPARE) {
        bail!("not enough memory to follow {} targets: choose packages with `-p`", targets.len());
    }
    let turn = scratch()?;
    let mut pids = vec![];
    for (t, k) in &targets {
        match unsafe { libc::fork() } {
            0 => {
                die_with_parent();
                crate::memory::separate();
                FOLLOWS.store(true, Relaxed);
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| follow(o, loaded, *k, t, &turn)));
                if let Ok(Err(e)) = r {
                    eprintln!("Error: {}: {e:?}", t.title());
                }
                std::process::exit(FAILED)
            }
            -1 => return Err(error()),
            pid => pids.push(pid),
        }
    }
    // Their copy is enough. A session has nothing to give back: it belongs to its base.
    if !crate::memory::separated() {
        unsafe {
            // The machine refers to the project: it goes first.
            drop(Box::from_raw(loaded.vm));
            drop(Box::from_raw(loaded.front));
        }
    }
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
            // In a session, the client asks for the tests again.
            crate::base::again("");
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
enum End {
    Running,
    /// Its exit code, and what this process does not have yet: empty if it has all, `None` if the tests ended the process
    /// before it could say it.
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
                let (args, before) = (args.to_vec(), vm.work());
                let code = fresh(vm, main, args);
                let needs = if vm.work() == before { Needs::default() } else { Needs::of(vm) };
                let _ = used.write_all(&needs.bytes());
                std::process::exit(code)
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
        End::Code(libc::WEXITSTATUS(st), Needs::read(&b))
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
    /// What runs before `main`.
    before: Vec<hir_def::StaticId>,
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
        // An inscription that comes or goes changes no function that the tests use, but it can change their result.
        let before = hir::attach_db(db, || self.vm().before_main(self.k.into()));
        if before != self.before {
            self.before = before;
            listed = true;
        }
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
fn follow(o: &Options, loaded: Loaded, k: Crate, t: &Target, turn: &File) -> anyhow::Result<()> {
    let Loaded { front, vm } = loaded;
    settle_in(unsafe { &(*front).db }, k, t)?;
    let (mut tests, mut own) = (vec![], false);
    let root = unsafe {
        loaded.become_tests(o, k, |db| {
            tests = for_harness(db, k, t);
            own = tests.is_empty() && entry(db, k, t, false).is_some();
            if own { String::new() } else { super::harness(&tests) }
        })
    };
    // From now on, the database changes only through the machine, which never runs anything here.
    let db: *mut RootDatabase = unsafe { &raw mut (*front).db };
    let shared: &'static RootDatabase = unsafe { &*db };
    let main = hir::attach_db(shared, || entry(shared, k, t, !own));
    let before = hir::attach_db(shared, || unsafe { &*vm }.before_main(k.into()));
    let mut f = Follower { o, t, k, front, vm, root, tests, own, main, before, whole: false };
    let both = Shared(vm, db);
    let workspace = std::fs::canonicalize(kaochbuan::project::real(&f.front().workspace))?;
    let first = main.context("the tests cannot be found again")?;
    let mut sources = Reloader::new(&workspace, &both, unsafe { &mut (*front).vfs }, first)?;
    let args = crate::argv(t.name.clone(), o)?;
    let turn = Turn(turn);

    // Since when the tests have to run, their process, and what remains to translate for the next one.
    let (mut due, mut running) = (Some(Instant::now()), None::<Run>);
    let (mut missing, mut tried, mut rehearsed) = (None::<Needs>, HashSet::new(), false);
    let (path, mut noted) = (profile(t), false);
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
                    f.whole = needs.as_ref().is_some_and(|n| n.used.is_empty());
                    if needs.is_some() && !f.whole {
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
            // For the next launch, above all with the service: its base prepares them for all the worktrees.
            if let Some(n) = missing.as_ref().filter(|_| !std::mem::replace(&mut noted, true)) {
                let old = std::fs::read(&path).ok().and_then(|b| Needs::read(&b));
                let _ = n.add(old, &path);
            }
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
            && needs.meet(f.vm(), main, &mut tried, STEP)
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
