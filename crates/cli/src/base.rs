//! A base keeps an analyzed and translated project, and creates a session by `fork` for each requested program.
//!
//! It has a single thread at the time of the `fork`, the only one that will exist in the session, and never runs the
//! program.
//! A request from its own folder updates it; for another worktree, the session is the one that adapts.
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    hash::{DefaultHasher, Hash, Hasher},
    os::{
        fd::{AsRawFd, FromRawFd, OwnedFd},
        unix::net::UnixStream,
    },
    panic::AssertUnwindSafe,
    path::{Path, PathBuf},
    sync::OnceLock,
    time::{Duration, Instant},
};

use anyhow::{Context, bail};
use hir_def::FunctionId;
use ide_db::RootDatabase;
use kaochbuan::{
    Machine,
    depend::Delta,
    project::{Front, alias, cache, digest, fix, logical, moved, real, stale_included},
};

use crate::{
    argv, edits, main_of, options,
    service::{idle, key, tree},
    watch,
    wire::{Program, Request, receive, say, wait},
};

/// The client, in a session.
static CLIENT: OnceLock<UnixStream> = OnceLock::new();
/// In a session, asks the client to start the program again; does not return. Elsewhere, no effect.
pub fn again(why: &str) {
    if let Some(c) = CLIENT.get() {
        say(c, &format!("again {why}"));
        unsafe { libc::_exit(0) }
    }
}

/// What decides the analysis, apart from the Rust sources.
#[derive(PartialEq, Default)]
struct Shape {
    /// Manifests, Cargo configuration, and files of the packages that have a build script.
    cargo: BTreeMap<PathBuf, u64>,
    env: u64,
    /// Other files of each package, which a macro can read.
    data: BTreeMap<PathBuf, u64>,
}
impl Shape {
    /// `f` is loaded from the repository `from`; the same packages are looked at in `to`.
    fn of(f: &Front, from: &Path, to: &Path, env: &[(std::ffi::OsString, std::ffi::OsString)]) -> Shape {
        let mut s = Shape::default();
        let read = |p: &Path| std::fs::read(p).ok().map(|b| digest(&b));
        let place = |p: &Path| moved(p, from, to).unwrap_or_else(|| p.to_owned());
        let short = |p: &Path| p.strip_prefix(to).unwrap_or(p).to_owned();
        for d in place(&f.workspace).ancestors().take_while(|d| d.starts_with(to)) {
            for n in [
                "Cargo.toml",
                "Cargo.lock",
                "rust-toolchain",
                "rust-toolchain.toml",
                ".cargo/config",
                ".cargo/config.toml",
            ] {
                let p = d.join(n);
                if let Some(h) = read(&p) {
                    s.cargo.insert(short(&p), h);
                }
            }
        }
        for (dir, scripted) in &f.packages {
            let dir = place(dir);
            for n in ["Cargo.toml", "build.rs"] {
                let p = dir.join(n);
                if let Some(h) = read(&p) {
                    s.cargo.insert(short(&p), h);
                }
            }
            let mut h = DefaultHasher::new();
            others(&dir, &dir, &mut h);
            let h = h.finish();
            if *scripted {
                s.cargo.insert(short(&dir), h);
            }
            s.data.insert(short(&dir), h);
        }
        let mut h = DefaultHasher::new();
        let mut env: Vec<_> = env
            .iter()
            .filter(|(k, _)| {
                k.to_str().is_some_and(|k| {
                    ["CARGO", "RUST", "CC", "CXX", "AR", "PKG_CONFIG", "KAO_CACHE", "PATH"]
                        .iter()
                        .any(|p| k.starts_with(p))
                        || k.ends_with("FLAGS")
                })
            })
            .collect();
        env.sort();
        env.hash(&mut h);
        s.env = h.finish();
        s
    }
}
/// Summarizes the non-Rust files of a package, without entering the packages it contains.
fn others(root: &Path, dir: &Path, h: &mut DefaultHasher) {
    let mut all: Vec<_> = std::fs::read_dir(dir).into_iter().flatten().flatten().collect();
    all.sort_by_key(|e| e.file_name());
    for e in all {
        let p = e.path();
        let Ok(t) = e.file_type() else { continue };
        if t.is_dir() {
            if !watch::skipped(&p) && !p.join("Cargo.toml").exists() {
                others(root, &p, h);
            }
            continue;
        }
        if p.extension().is_some_and(|x| x == "rs")
            || matches!(e.file_name().to_str(), Some("Cargo.toml" | "Cargo.lock" | ".git"))
        {
            continue;
        }
        p.strip_prefix(root).ok().hash(h);
        let Ok(m) = std::fs::metadata(&p) else { continue };
        m.len().hash(h);
        // Too large to be read each time: the date is enough, at worst macros are redone for nothing.
        if m.len() > 1 << 20 {
            m.modified().ok().hash(h);
        } else if m.is_file() {
            std::fs::read(&p).map(|b| digest(&b)).ok().hash(h);
        }
    }
}

struct World {
    front: *mut Front,
    vm: *mut Machine<'static>,
    main: FunctionId,
    krate: hir::Crate,
    project: PathBuf,
    top: PathBuf,
    shape: Shape,
    /// Functions that the last change of version kept, and those there were.
    reused: Option<(usize, usize)>,
    /// `KAO_CHECK`.
    check: bool,
}
impl World {
    fn load(
        project: &Path,
        bin: Option<&str>,
        env: &[(std::ffi::OsString, std::ffi::OsString)],
    ) -> anyhow::Result<World> {
        let front = Box::into_raw(Box::new(kaochbuan::project::load(project)?));
        // The rust-analyzer database lives as long as the process, and changes only when no program is running.
        let db: &'static RootDatabase = unsafe { &(*front).db };
        kaochbuan::names::resolve(db, bin);
        let (main, krate, _) = hir::attach_db(db, || main_of(db, bin))?;
        let vm = Box::into_raw(Machine::new(db, krate.into()).live());
        unsafe {
            (*vm).follow();
        }
        let top = tree(project).0;
        let shape = Shape::of(unsafe { &*front }, &top, &top, env);
        Ok(World { front, vm, main, krate, project: project.to_owned(), top, shape, reused: None, check: false })
    }
    fn front(&mut self) -> &mut Front {
        unsafe { &mut *self.front }
    }
    fn db(&self) -> &'static RootDatabase {
        unsafe { &(*self.front).db }
    }

    /// State of the disk in this repository, by default that of the base.
    fn look(&self, to: Option<&Path>, env: &[(std::ffi::OsString, std::ffi::OsString)]) -> Shape {
        Shape::of(unsafe { &*self.front }, &self.top, to.unwrap_or(&self.top), env)
    }
    /// Reloads the crate graph, keeping the crates that did not change. If `moved` is set, `project` is another
    /// worktree, and its files take the identity of those of the base.
    fn open(&mut self, project: &Path, bin: Option<&str>, shape: &Shape, moved: bool) -> anyhow::Result<()> {
        self.seal();
        self.front().open(project)?;
        // After the build scripts: they may have generated some of these files.
        let data = self.other_data(shape);
        self.project = project.to_owned();
        if !moved {
            self.top = tree(project).0;
        }
        // Before resolving names: changing the environment of a crate forces them to be resolved again.
        let read = self.front().refresh_macros(&data, moved);
        let mut delta = std::mem::take(&mut self.front().delta);
        delta.env.extend(&read);
        let lost = read.into_iter().collect::<HashSet<_>>();
        kaochbuan::names::resolve(self.db(), bin);
        let (main, krate, _) = hir::attach_db(self.db(), || main_of(self.db(), bin))?;
        (self.main, self.krate) = (main, krate);
        crate::memory::trim();
        let mut kept = self.front().without(&lost);
        kept.retain(|k| unsafe { &*self.front }.kept.contains(k));
        self.switch(&kept, &delta);
        if moved {
            unsafe {
                (*self.vm).relocate();
            }
        }
        Ok(())
    }
    /// Packages whose non-Rust files changed, or that include such a file from elsewhere.
    fn other_data(&self, shape: &Shape) -> HashSet<PathBuf> {
        let mut all = stale_included();
        all.extend(
            shape.data.iter().filter(|(p, h)| self.shape.data.get(*p) != Some(h)).map(|(p, _)| self.top.join(p)),
        );
        all
    }
    fn switch(&mut self, kept: &HashSet<base_db::Crate>, delta: &Delta) {
        let files = self.front().sources();
        let (kept, had) = hir::attach_db(self.db(), || unsafe {
            (*self.vm).switch(&self.project, self.krate.into(), &files, kept, delta)
        });
        if had != 0 {
            self.reused = Some((kept, had));
        }
        if self.check {
            let bad = hir::attach_db(self.db(), || unsafe { (*self.vm).check_kept() });
            eprintln!("[kaochbuan] check: {kept} functions kept, {} differences", bad.len());
            for b in bad.iter().take(50) {
                eprintln!("[kaochbuan] kept by mistake: {b}");
            }
        }
    }
    /// Notes what the translated code depends on, while its sources are still there.
    fn seal(&mut self) {
        let files = self.front().sources();
        hir::attach_db(self.db(), || unsafe { (*self.vm).seal(&files) });
    }

    /// Rust files whose content is no longer that of the base.
    fn changes(&mut self) -> Vec<(Option<vfs::FileId>, PathBuf, Option<String>)> {
        let f = unsafe { &*self.front };
        let mut dirs = f.local.clone();
        dirs.sort();
        let dirs = dirs.into_iter().fold(vec![], |mut v: Vec<PathBuf>, d| {
            if v.last().is_none_or(|l| !d.starts_with(l)) {
                v.push(d);
            }
            v
        });
        let ours = |p: &Path| p.extension().is_some_and(|e| e == "rs") && dirs.iter().any(|d| p.starts_with(d));
        let known: HashMap<PathBuf, vfs::FileId> = f
            .vfs
            .iter()
            .filter(|(id, _)| f.vfs.exists(*id))
            .filter_map(|(id, p)| Some((PathBuf::from(p.as_path()?.as_str()), id)))
            .filter(|(p, _)| ours(p))
            .collect();
        let mut out = vec![];
        for (p, id) in &known {
            use base_db::SourceDatabase;
            let old = f.db.file_text(*id).text(&f.db);
            match std::fs::read_to_string(real(p)) {
                Ok(t) if **old == *t || fix(&f.db, *id, &t).is_some_and(|t| **old == *t) => {}
                Ok(t) => out.push((Some(*id), real(p), Some(t))),
                Err(_) => out.push((Some(*id), real(p), None)),
            }
        }
        for d in &dirs {
            watch::rust_files(&real(d), &mut |p| {
                if !known.contains_key(&logical(&p))
                    && let Ok(t) = std::fs::read_to_string(&p)
                {
                    out.push((None, p, Some(t)));
                }
            });
        }
        out
    }
    /// Follows the state of the disk, where `alias` leads, without rereading the crate graph.
    /// False if nothing changed.
    fn update(&mut self, shape: &Shape, moved: bool) -> bool {
        self.seal();
        let files = self.changes();
        let db = unsafe { &raw mut (*self.front).db };
        let mut known: HashMap<PathBuf, vfs::FileId> =
            self.front().vfs.iter().filter_map(|(f, p)| Some((real(p.as_path()?.as_ref()), f))).collect();
        let edits = edits(&mut self.front().vfs, &mut known, files);
        let ids: Vec<_> = edits.iter().map(|e| e.file).collect();
        for e in &edits {
            if let Some((_, near)) = &e.new {
                self.front().adopt(e.file, *near);
            }
        }
        let mut touched =
            self.front().crates_of(&edits.iter().filter(|e| e.new.is_none()).map(|e| e.file).collect::<Vec<_>>());
        if !edits.is_empty() {
            unsafe {
                (*self.vm).apply(db, &edits);
            }
        }
        touched.extend(self.front().crates_of(&ids));
        let data = self.other_data(shape);
        let delta = Delta { env: self.front().refresh_macros(&data, moved).into_iter().collect(), ..Delta::default() };
        touched.extend(&delta.env);
        let any = !edits.is_empty() || !touched.is_empty();
        // No program is running: nothing of the old version has to survive, unlike in a reload.
        if any {
            let bin = self.krate.display_name(self.db()).map(|n| n.to_string());
            kaochbuan::names::resolve(self.db(), bin.as_deref());
            let kept = self.front().without(&touched);
            self.switch(&kept, &delta);
        }
        if moved {
            unsafe {
                (*self.vm).relocate();
            }
        }
        any
    }
    /// Reloads a source, then puts it back: the tracking tables fill up and the superfluous analysis goes away here, once
    /// and for all, instead of in each session.
    fn rehearse(&mut self) {
        use base_db::SourceDatabase;
        let db = unsafe { &raw mut (*self.front).db };
        // Before the cleanup: this reads the macros again.
        self.seal();
        let file = self.krate.root_file(self.db());
        let text = self.db().file_text(file).text(self.db()).to_string();
        for t in [format!("{text}\n"), text] {
            unsafe {
                (*self.vm).reload(db, &[kaochbuan::reload::Edit { file, text: Some(t), new: None }]);
                (*self.vm).tidy(db);
            }
        }
        self.seal();
        let (have, wanted) =
            (unsafe { (*self.vm).used() }.into_iter().collect::<HashSet<_>>(), self.profile().unwrap_or_default());
        eprintln!(
            "[base] {} ready: {} of the {} functions already used, {} MB after cleanup",
            self.project.display(),
            have.intersection(&wanted).count(),
            wanted.len(),
            crate::service::rss(std::process::id())
        );
    }
    /// Where the sessions of all worktrees note the functions this program uses.
    fn profile_path(&self) -> PathBuf {
        let bin = self.krate.display_name(self.db()).map_or_default(|n| n.to_string());
        cache()
            .join("profiles")
            .join(format!("{:016x}", digest(key(&self.project).join(bin).as_os_str().as_encoded_bytes())))
    }
    fn profile(&self) -> Option<HashSet<u64>> {
        Some(std::fs::read(self.profile_path()).ok()?.as_chunks().0.iter().map(|b| u64::from_ne_bytes(*b)).collect())
    }
    fn prepare(&self, budget: Duration, tried: &mut HashSet<usize>) -> bool {
        unsafe { (*self.vm).prepare(self.main, budget, Some(&self.profile().unwrap_or_default()), tried) }
    }
}

/// Functions noted at most for a program.
pub const PROFILE_MAX: usize = 1 << 20;
/// Notes what the program of this session used.
struct Profile {
    vm: *const Machine<'static>,
    path: PathBuf,
}
unsafe impl Send for Profile {}
unsafe impl Sync for Profile {}
static PROFILE: OnceLock<Profile> = OnceLock::new();
/// Adds the functions that were used to the profile. Outside a session, no effect.
pub fn note_profile() {
    let Some(p) = PROFILE.get() else { return };
    let old = std::fs::read(&p.path).unwrap_or_default();
    let mut all: Vec<u64> =
        old.as_chunks().0.iter().map(|b| u64::from_ne_bytes(*b)).chain(unsafe { (*p.vm).used() }).collect();
    all.sort();
    all.dedup();
    if all.len() * 8 == old.len() {
        return;
    }
    // Each modification adds the new form of some functions: from time to time, only what this program uses is kept.
    if all.len() > PROFILE_MAX {
        all = unsafe { (*p.vm).used() };
    }
    let new = p.path.with_extension(std::process::id().to_string());
    let _ = p.path.parent().map(std::fs::create_dir_all);
    if std::fs::write(&new, all.iter().flat_map(|n| n.to_ne_bytes()).collect::<Vec<_>>()).is_ok() {
        let _ = std::fs::rename(&new, &p.path);
    }
}

struct Session {
    pid: libc::pid_t,
    end: OwnedFd,
    client: UnixStream,
}

pub fn main() -> anyhow::Result<()> {
    // The channel to the service, passed as standard input. The program does not inherit it.
    let control = unsafe {
        let f = libc::fcntl(0, libc::F_DUPFD_CLOEXEC, 3);
        let n = libc::open(c"/dev/null".as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC);
        libc::dup2(n, 0);
        libc::close(n);
        UnixStream::from_raw_fd(f)
    };
    let mut control = Some(control);
    let mut world: Option<World> = None;
    let mut sessions: Vec<Session> = vec![];
    // Translation ahead of time: what has been seen, as long as some remains.
    let mut todo: Option<HashSet<usize>> = None;
    let mut settled = false;
    loop {
        let fds: Vec<_> =
            control.iter().map(AsRawFd::as_raw_fd).chain(sessions.iter().map(|s| s.end.as_raw_fd())).collect();
        if fds.is_empty() {
            return Ok(());
        }
        let delay = if todo.is_some() {
            Some(if world.as_ref().is_some_and(|w| w.profile().is_some()) {
                Duration::ZERO
            } else {
                Duration::from_millis(300)
            })
        } else {
            sessions.is_empty().then(idle)
        };
        let ready = wait(&fds, delay)?;
        if ready.is_empty() {
            let (Some(tried), Some(w)) = (&mut todo, &mut world) else { return Ok(()) };
            // Nothing to prepare as long as no program has told what it uses.
            if w.profile().is_none() {
                if sessions.is_empty() {
                    todo = None;
                }
                continue;
            }
            if w.prepare(Duration::from_millis(50), tried) {
                if !settled {
                    w.rehearse();
                }
                (settled, todo) = (true, None);
            }
            continue;
        }
        sessions.retain(|s| {
            if ready.contains(&s.end.as_raw_fd()) {
                finish(s);
                false
            } else {
                true
            }
        });
        let Some(c) = control.as_ref().filter(|c| ready.contains(&c.as_raw_fd())) else { continue };
        let Ok(Some((fields, mut fds))) = receive(c) else {
            control = None;
            todo = None;
            continue;
        };
        let Some(program) = Request::of(fields).program.filter(|_| fds.len() == 4) else { continue };
        let client = UnixStream::from(fds.remove(0));
        match request(&mut world, &program) {
            Ok(fresh) => {
                if fresh {
                    todo = Some(HashSet::new());
                }
                // When what will be used is known, better do it here: the session would need it right away.
                if fresh
                    && !settled
                    && let (Some(tried), Some(w)) = (&mut todo, &mut world)
                    && w.profile().is_some()
                    && w.prepare(Duration::from_secs(10), tried)
                {
                    w.rehearse();
                    (settled, todo) = (true, None);
                }
                kaochbuan::settle();
                alone();
                let pid = unsafe { libc::fork() };
                if pid == 0 {
                    // A base not prepared yet is going to change anyway: might as well use its holes.
                    if settled {
                        crate::memory::separate();
                    }
                    // Without this, the end of the other programs would never be seen.
                    drop((control, sessions));
                    let w = world.as_mut().expect("project loaded");
                    let code = std::panic::catch_unwind(AssertUnwindSafe(|| session(w, &program, fds, client)));
                    match code {
                        Ok(Ok(c)) => std::process::exit(c),
                        Ok(Err(e)) => eprintln!("Error: {e:?}"),
                        Err(_) => {}
                    }
                    std::process::exit(1);
                }
                let end = if pid > 0 { unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) as i32 } } else { -1 };
                if end < 0 {
                    say(&client, &format!("error creating the session: {}", std::io::Error::last_os_error()));
                    continue;
                }
                unsafe {
                    libc::fcntl(end, libc::F_SETFD, libc::FD_CLOEXEC);
                }
                sessions.push(Session { pid, end: unsafe { OwnedFd::from_raw_fd(end) }, client });
            }
            Err(e) => say(&client, &format!("error {e:?}")),
        }
    }
}
fn finish(s: &Session) {
    let mut st = 0;
    unsafe {
        libc::waitpid(s.pid, &mut st, 0);
    }
    say(
        &s.client,
        &if libc::WIFSIGNALED(st) {
            format!("signal {}", libc::WTERMSIG(st))
        } else {
            format!("exit {}", libc::WEXITSTATUS(st))
        },
    );
}
/// Waits for the end of transient threads: only this one and the first of the process, which sleeps, must remain.
fn alone() {
    let names = || -> Vec<String> {
        std::fs::read_dir("/proc/self/task")
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|t| std::fs::read_to_string(t.path().join("comm")).ok())
            .map(|n| n.trim().to_owned())
            .collect()
    };
    let end = Instant::now() + Duration::from_secs(1);
    while names().len() > 2 {
        if Instant::now() > end {
            eprintln!("[base] extra threads at the time of the fork: {:?}", names());
            return;
        }
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// Brings the base to a state where it can serve this request. True if it changed: it has to be prepared again.
fn request(world: &mut Option<World>, p: &Program) -> anyhow::Result<bool> {
    // The options carry a path relative to the client, but the base only reads the binary name from them.
    let (project, env, bin) = (&p.project, &p.env, p.bin());
    let Some(w) = world else {
        *world = Some(World::load(project, bin, env)?);
        return Ok(true);
    };
    if w.project != *project {
        return Ok(false);
    }
    let shape = w.look(None, env);
    let fresh = if shape.cargo != w.shape.cargo || shape.env != w.shape.env {
        set_env(env);
        w.open(project, bin, &shape, false)?;
        w.shape = w.look(None, env);
        true
    } else {
        let any = w.update(&shape, false);
        w.shape = shape;
        any
    };
    // The session will load its C libraries itself.
    unsafe {
        (*w.vm).set_libs(None);
    }
    Ok(fresh)
}
fn set_env(env: &[(std::ffi::OsString, std::ffi::OsString)]) {
    // No other thread is running.
    for (k, _) in std::env::vars_os() {
        unsafe {
            std::env::remove_var(k);
        }
    }
    for (k, v) in env {
        unsafe {
            std::env::set_var(k, v);
        }
    }
}

/// The process of the program.
fn session(w: &mut World, p: &Program, fds: Vec<OwnedFd>, client: UnixStream) -> anyhow::Result<i32> {
    let start = Instant::now();
    set_env(&p.env);
    unsafe {
        libc::setsid();
        for (i, f) in fds.iter().enumerate() {
            libc::dup2(f.as_raw_fd(), i as i32);
        }
    }
    drop(fds);
    w.reused = None;
    w.check = p.env.iter().any(|(k, v)| k == "KAO_CHECK" && v == "1");
    std::env::set_current_dir(&p.cwd).with_context(|| p.cwd.display().to_string())?;
    say(&client, &format!("pid {}", std::process::id()));
    let c = client.try_clone()?;
    // A client that disappears takes its program with it, like a terminal being closed.
    std::thread::Builder::new().name("client".into()).spawn(move || {
        let _ = std::io::Read::read(&mut &c, &mut [0; 1]);
        unsafe {
            libc::kill(libc::getpid(), libc::SIGHUP);
        }
        std::thread::sleep(Duration::from_secs(2));
        unsafe { libc::_exit(129) }
    })?;
    let _ = CLIENT.set(client);

    let o = options(&p.args)?;
    let mut how = "";
    if w.project != o.project {
        let top = tree(&o.project).0;
        alias(Some((w.top.clone(), top.clone())));
        let shape = w.look(Some(&top), &p.env);
        if shape.cargo != w.shape.cargo || shape.env != w.shape.env {
            how = ", by changing the graph";
            w.open(&o.project, o.bin.as_deref(), &shape, true)?;
        } else {
            how = ", as a modification";
            w.update(&shape, true);
        }
    }
    let db = w.db();
    let found = hir::attach_db(db, || main_of(db, o.bin.as_deref()));
    let (main, krate, name) = found.inspect_err(|e| crate::explain(&o, e))?;
    crate::check::start(&o);
    if krate != w.krate {
        w.krate = krate;
        let kept = w.front().without(&HashSet::new());
        w.switch(&kept, &Delta::default());
    }
    let vm = unsafe { &mut *w.vm };
    vm.set_libs(Some(&o.project));
    vm.unfollow();
    if !how.is_empty() {
        crate::memory::trim();
    }
    let _ = PROFILE.set(Profile { vm, path: w.profile_path() });
    // For a program that does not stop by itself.
    kaochbuan::deep_thread("profile").spawn(|| {
        for s in [5, 60] {
            std::thread::sleep(Duration::from_secs(s));
            note_profile();
        }
    })?;
    if !o.quiet {
        let kept = w.reused.map_or_default(|(n, all)| format!(", {n} functions kept of {all}"));
        eprintln!("[kaochbuan] project ready in {:.1?}{how}{kept}", start.elapsed());
    }
    let argv = argv(name, &o)?;
    if o.watch {
        return watch(&o, unsafe { &raw mut (*w.front).db }, unsafe { &mut (*w.front).vfs }, w.vm, main, &argv);
    }
    // A fresh `main`, without the stack of the base.
    struct Vm(*const Machine<'static>);
    unsafe impl Send for Vm {}
    let vm = Vm(w.vm);
    let r = kaochbuan::deep_thread("main")
        .spawn(move || {
            let vm = vm;
            unsafe { &*vm.0 }.main(main, &argv).map_err(|e| format!("{e:?}"))
        })?
        .join();
    note_profile();
    match r {
        Ok(Ok(code)) => {
            if code != 0 && !kaochbuan::traps().is_empty() {
                crate::check::explain(&o);
            }
            Ok(code)
        }
        Ok(Err(e)) => {
            crate::check::explain(&o);
            bail!(e)
        }
        Err(_) => Ok(1),
    }
}
