//! `kaochbuan run` runs a Cargo project without compiling it; `kaochbuan watch` also reloads its sources.
//! With `--service`, the program comes from a service shared by all projects (ADR 0002).
mod base;
mod check;
mod clean;
mod client;
mod memory;
mod service;
mod test;
mod watch;
mod wire;

use std::{
    collections::{BTreeSet, HashMap},
    ffi::CString,
    os::unix::process::CommandExt,
    panic::AssertUnwindSafe,
    path::{Path, PathBuf},
    sync::{Condvar, Mutex},
    time::{Duration, Instant},
};

use anyhow::{Context, bail};
use hir::{Crate, DefWithBody, ModuleDef};
use hir_def::DefWithBodyId;
use ide_db::RootDatabase;
use kaochbuan::{
    Fault, Machine, included,
    project::{Front, load},
    reload::{Edit, Report, syntax_error},
};

pub struct Options {
    project: PathBuf,
    bin: Option<String>,
    args: Vec<String>,
    quiet: bool,
    watch: bool,
    check: bool,
    full_errors: bool,
    eco: bool,
    service: bool,
    natives: Vec<String>,
    /// Options of `cargo check`: what is checked.
    checked: Vec<String>,
}
impl Options {
    fn new(watch: bool) -> Options {
        Options {
            project: ".".into(),
            bin: None,
            args: vec![],
            quiet: false,
            watch,
            check: true,
            full_errors: false,
            eco: false,
            service: false,
            natives: vec![],
            checked: vec![],
        }
    }
}

fn options(a: &[String]) -> anyhow::Result<Options> {
    let usage = "usage: kaochbuan run|watch [--bin <name>] [--quiet] [--no-check | --full-errors] [--service | [--eco] [--native <dependencies>]] [<project>] [-- <arguments>]\n       kaochbuan test [--watch] [--service] [--workspace | -p <package>] [<filter>] [-- <options of libtest>]\n       kaochbuan list|stop|clean";
    let mut a = a.iter().cloned();
    let watch = match a.next().as_deref() {
        Some("run") => false,
        Some("watch") => true,
        _ => bail!(usage),
    };
    let mut o = Options::new(watch);
    o.service = std::env::var_os("KAO_SERVICE").is_some_and(|v| v == "1");
    while let Some(x) = a.next() {
        match x.as_str() {
            "--" => {
                o.args = a.collect();
                break;
            }
            "--bin" => o.bin = Some(a.next().context(usage)?),
            "--native" => o.natives = a.next().context(usage)?.split(',').map(str::to_owned).collect(),
            "--service" => o.service = true,
            "--no-check" => o.check = false,
            "--full-errors" => o.full_errors = true,
            "--eco" => o.eco = true,
            "--quiet" => o.quiet = true,
            x if x.starts_with('-') => bail!("unknown option: {x}\n{usage}"),
            x => o.project = x.into(),
        }
    }
    if o.service && o.eco {
        bail!("--eco does not work with --service: the project is loaded only once there")
    }
    if o.service && !o.natives.is_empty() {
        bail!("--native does not work with --service yet");
    }
    o.project = std::fs::canonicalize(&o.project).with_context(|| o.project.display().to_string())?;
    Ok(o)
}

/// Beginning of the error of a project without `main`: also the case if its file has a syntax error.
const NO_BINARY: &str = "no binary";

/// `main` function of the requested binary, and its crate.
fn main_of(db: &RootDatabase, bin: Option<&str>) -> anyhow::Result<(hir_def::FunctionId, Crate, String)> {
    let mut found = vec![];
    for krate in Crate::all(db).into_iter().filter(|k| k.origin(db).is_local()) {
        let Some(name) = krate.display_name(db).map(|n| n.to_string()) else { continue };
        if bin.is_some_and(|b| b.replace('-', "_") != name.replace('-', "_")) {
            continue;
        }
        for d in krate.root_module(db).declarations(db) {
            if let ModuleDef::Function(f) = d
                && f.name(db).as_str() == "main"
                && let Ok(DefWithBodyId::FunctionId(id)) = DefWithBodyId::try_from(DefWithBody::from(f))
            {
                found.push((id, krate, name.clone()));
            }
        }
    }
    // Build scripts also have a `main`.
    found.retain(|f| !f.2.starts_with("build_script"));
    match found.len() {
        0 => bail!("{NO_BINARY}{}", bin.map_or_default(|b| format!(" named {b}"))),
        1 => Ok(found.remove(0)),
        _ => bail!(
            "several binaries, choose one with --bin: {}",
            found.iter().map(|f| f.2.as_str()).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// Reopens the program from scratch, in place of this process.
fn restart(why: &str) -> ! {
    // The process of a target: the one that started it reopens them all.
    test::again(why);
    // In a session, the client is the one that asks for the program again.
    base::again(why);
    eprintln!("[kaochbuan] restarting: {why}");
    let e = std::process::Command::new(std::env::current_exe().expect("current executable"))
        .args(std::env::args_os().skip(1))
        .exec();
    eprintln!("[kaochbuan] cannot restart: {e}");
    std::process::exit(1)
}

fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("service") => return service::main(),
        Some("list" | "stop") => std::process::exit(client::ask(&args[0])?),
        Some("test") => {
            let code = kaochbuan::deep_thread("main").spawn(move || test::main(&args))?.join().expect("main thread")?;
            std::process::exit(code)
        }
        Some("clean") => return clean::main(),
        Some("checker") => return check::main(&args[1..]),
        // Started by the service.
        Some("base") => {
            kaochbuan::deep_thread("main").spawn(base::main)?.join().expect("base")?;
            return Ok(());
        }
        _ => {}
    }
    let o = options(&args)?;
    if o.service {
        std::process::exit(client::run(&o, &args)?);
    }
    let code = kaochbuan::deep_thread("main").spawn(move || run(o))?.join().expect("main thread")?;
    std::process::exit(code)
}

/// If this error may come from code that rustc rejects, shows what rustc says of it.
fn explain(o: &Options, e: &anyhow::Error) {
    if e.to_string().starts_with(NO_BINARY) {
        check::explain(o);
    }
}

fn argv(name: String, o: &Options) -> anyhow::Result<Vec<CString>> {
    Ok(std::iter::once(name).chain(o.args.iter().cloned()).map(CString::new).collect::<Result<_, _>>()?)
}

fn run(o: Options) -> anyhow::Result<i32> {
    let t = Instant::now();
    let Front { mut db, vfs, .. } = load(&o.project)?;
    if o.eco {
        kaochbuan::memory::resolve(&mut db, o.bin.as_deref());
    } else {
        kaochbuan::names::resolve(&db, o.bin.as_deref());
    }
    if !o.quiet {
        eprintln!("[kaochbuan] project loaded in {:.1?}", t.elapsed());
    }
    // The database lives as long as the process, and changes only through `Machine::reload`.
    let db: *mut RootDatabase = Box::into_raw(Box::new(db));
    let shared: &'static RootDatabase = unsafe { &*db };
    let found = hir::attach_db(shared, || main_of(shared, o.bin.as_deref()));
    let (main, krate, name) = found.inspect_err(|e| explain(&o, e))?;
    check::start(&o);
    let args = argv(name, &o)?;
    let bin = args[0].to_str()?.to_owned();
    let vm = Machine::new(shared, krate.into())
        .with_libs(&o.project)
        .with_natives(&o.project, &bin, &o.natives)
        .map_err(anyhow::Error::msg)?;
    let vm = if o.eco { unsafe { vm.with_economy(db) } } else { vm };
    if !o.watch {
        // The end of the program does not wait for the cleanup: the machine stays valid until the very end.
        let vm: &'static Machine<'static> = Box::leak(vm);
        let shared = Shared(vm, db);
        kaochbuan::deep_thread("cleanup").spawn(move || {
            let s = shared;
            unsafe { s.vm().keep_tidy(s.1) }
        })?;
        return match vm.main(main, &args) {
            Ok(code) => Ok(code),
            Err(e) => {
                check::explain(&o);
                bail!("{e:?}")
            }
        };
    }
    let mut vfs = vfs;
    watch(&o, db, &mut vfs, Box::leak(vm.live()), main, &args)
}

/// File, known or not, its path and its new text, `None` if it no longer exists.
type File = (Option<vfs::FileId>, PathBuf, Option<String>);
/// Prepares these modifications for the machine, and updates the known files.
fn edits(vfs: &mut vfs::Vfs, known: &mut HashMap<PathBuf, vfs::FileId>, files: Vec<File>) -> Vec<Edit> {
    let mut edits = vec![];
    for (id, p, text) in files {
        let Some(path) = kaochbuan::project::logical(&p).to_str().map(|p| vfs::VfsPath::new_real_path(p.to_owned()))
        else {
            continue;
        };
        let near = known
            .iter()
            .max_by_key(|(k, _)| k.components().zip(p.components()).take_while(|(a, b)| a == b).count())
            .map(|k| *k.1);
        if id.is_none() || text.is_none() {
            vfs.set_file_contents(path.clone(), text.as_ref().map(|t| t.clone().into_bytes()));
            vfs.take_changes();
        }
        match (id, text) {
            (Some(file), None) => {
                known.remove(&p);
                edits.push(Edit { file, text: None, new: None });
            }
            (Some(file), text) => edits.push(Edit { file, text, new: None }),
            (None, text) => {
                if let (Some((file, _)), Some(near)) = (vfs.file_id(&path), near) {
                    known.insert(p, file);
                    edits.push(Edit { file, text, new: Some((path, near)) });
                }
            }
        }
    }
    edits
}

/// The lock of the machine protects everything it shares between threads.
struct Shared(*const Machine<'static>, *mut RootDatabase);
unsafe impl Sync for Shared {}
unsafe impl Send for Shared {}
impl Shared {
    fn vm(&self) -> &Machine<'static> {
        unsafe { &*self.0 }
    }
}

/// Applies the modifications of the sources to the machine while the program runs.
struct Reloader<'a> {
    project: &'a Path,
    vm: &'a Shared,
    vfs: &'a mut vfs::Vfs,
    main: hir_def::FunctionId,
    sources: watch::Sources,
    /// Files of the project that the machine knows.
    known: HashMap<PathBuf, vfs::FileId>,
    /// Modified files, not applied yet.
    todo: BTreeSet<PathBuf>,
}
impl<'a> Reloader<'a> {
    fn new(
        project: &'a Path,
        vm: &'a Shared,
        vfs: &'a mut vfs::Vfs,
        main: hir_def::FunctionId,
    ) -> anyhow::Result<Reloader<'a>> {
        let known: HashMap<PathBuf, vfs::FileId> = vfs
            .iter()
            .filter_map(|(f, p)| Some((kaochbuan::project::real(p.as_path()?.as_ref()), f)))
            .filter(|(p, f)| ours(project, p) && vfs.exists(*f))
            .collect();
        let mut dirs: Vec<PathBuf> = known.keys().filter_map(|p| p.parent().map(Path::to_owned)).collect();
        dirs.extend(
            std::fs::read_dir(project)?.flatten().map(|e| e.path()).filter(|p| p.is_dir() && !watch::skipped(p)),
        );
        dirs.sort();
        // A folder is watched with its subfolders.
        let dirs = dirs.into_iter().fold(vec![], |mut v: Vec<PathBuf>, d| {
            if d != project && v.last().is_none_or(|l| !d.starts_with(l)) {
                v.push(d);
            }
            v
        });
        let sources = watch::Sources::new(project, &dirs)?;
        Ok(Reloader { project, vm, vfs, main, sources, known, todo: BTreeSet::new() })
    }
    /// Waits for modifications and adds them to those that remain; returns the time of the first one. `None`: nothing
    /// changed `within` this time.
    fn wait(&mut self, within: Option<Duration>) -> Option<Instant> {
        let (project, known) = (self.project, &self.known);
        let (paths, seen) = self.sources.next(within, |p| {
            ours(project, p)
                && !(p.is_dir() && watch::skipped(p))
                && (is_c(p)
                    || included(p)
                    || is(p, "rs")
                    || is(p, "toml")
                    || p.is_dir()
                    || known.keys().any(|k| k.starts_with(p)))
        })?;
        // Cargo will rebuild the library at the next load; the one that is loaded cannot be replaced.
        if let Some(p) = paths.iter().find(|p| {
            p.file_name().is_some_and(|n| n == "build.rs") && known.contains_key(*p)
                || is_c(p) && self.vm.vm().uses_c()
                || included(p)
        }) {
            restart(&format!("{} changed", p.display()));
        }
        for p in paths {
            // A folder that is created, moved or removed does not always report its files.
            if p.is_dir() {
                watch::rust_files(&p, &mut |f| {
                    if ours(project, &f) && !known.contains_key(&f) {
                        self.todo.insert(f);
                    }
                });
            } else if is(&p, "rs") || is(&p, "toml") {
                self.todo.insert(p);
            } else {
                self.todo.extend(known.keys().filter(|k| k.starts_with(&p) && !k.exists()).cloned());
            }
        }
        Some(seen)
    }
    /// Reads the modified files. `None`: one of them is half written, everything will be taken up again next time.
    fn read(&mut self) -> Option<Vec<File>> {
        // Many editors replace the file: it can be missing for a moment.
        if self.todo.iter().any(|p| self.known.contains_key(p) && !p.exists()) {
            std::thread::sleep(Duration::from_millis(20));
        }
        let mut files: Vec<File> = vec![];
        for p in &self.todo {
            let text = std::fs::read_to_string(p);
            match (self.known.get(p), text) {
                (Some(_), Ok(_)) if is(p, "toml") => restart(&format!("{} changed", p.display())),
                (None, Ok(_)) if p.file_name().is_some_and(|n| n == "Cargo.toml") => {
                    restart(&format!("{} changed", p.display()))
                }
                (known, Ok(text)) if is(p, "rs") => files.push((known.copied(), p.clone(), Some(text))),
                (Some(f), Err(e)) if is(p, "rs") && e.kind() == std::io::ErrorKind::NotFound => {
                    files.push((Some(*f), p.clone(), None));
                }
                _ => {}
            }
        }
        if let Some((p, (line, m))) = files.iter().find_map(|(_, p, t)| Some((p, syntax_error(t.as_deref()?)?))) {
            eprintln!("[kaochbuan] {}:{line}: {m}; the previous version keeps running", p.display());
            return None;
        }
        self.todo.clear();
        Some(files)
    }
    fn apply(&self, edits: &[Edit]) -> Report {
        loop {
            // A change that rust-analyzer or we could not follow: start again from scratch.
            match std::panic::catch_unwind(AssertUnwindSafe(|| unsafe { self.vm.vm().reload(self.vm.1, edits) })) {
                Ok(Some(r)) => return r,
                Ok(None) => std::thread::sleep(Duration::from_micros(200)),
                Err(_) => restart("this change cannot be applied while the program runs"),
            }
        }
    }
    /// Reads the modified files and prepares them for the machine. Empty: nothing to apply for now.
    fn edits(&mut self) -> Vec<Edit> {
        let Some(files) = self.read() else { return vec![] };
        edits(self.vfs, &mut self.known, files)
    }
    /// Waits for modifications and applies them. True if the program is no longer the same.
    fn turn(&mut self) -> bool {
        let Some(seen) = self.wait(None) else { return false };
        let edits = self.edits();
        if edits.is_empty() {
            return false;
        }
        let report = self.apply(&edits);
        if let Some(why) = &report.restart {
            restart(why);
        }
        if report.gone.contains(&self.main) {
            restart("`main` was removed or renamed");
        }
        if report.idle {
            for w in &report.warnings {
                eprintln!("[kaochbuan] {w}");
            }
            return false;
        }
        show(&report, seen);
        true
    }
}

/// Runs `main` again after each modification that follows its end, and applies the others while it runs.
fn watch(
    o: &Options,
    db: *mut RootDatabase,
    vfs: &mut vfs::Vfs,
    vm: *const Machine<'static>,
    main: hir_def::FunctionId,
    args: &[CString],
) -> anyhow::Result<i32> {
    let vm = Shared(vm, db);
    let mut reloader = Reloader::new(&o.project, &vm, vfs, main)?;
    // Number of versions applied.
    let state = (Mutex::new(0u64), Condvar::new());
    std::thread::scope(|s| {
        let (vm, state) = (&vm, &state);
        kaochbuan::deep_thread("reload").spawn_scoped(s, move || {
            loop {
                if reloader.turn() {
                    *state.0.lock().unwrap() += 1;
                    state.1.notify_all();
                }
            }
        })?;
        // Once the program is started, loading leaves a lot of useless memory: a third on ripgrep.
        // A session of a prepared base has nothing to give back, and this cleanup would copy shared memory in it.
        if !memory::separated() {
            kaochbuan::deep_thread("cleanup").spawn_scoped(s, move || unsafe { vm.vm().keep_tidy(vm.1) })?;
        }
        // Each run has its own thread: its `thread_local!` start from scratch.
        for turn in 0.. {
            let start = Instant::now();
            let version = *state.0.lock().unwrap();
            kaochbuan::deep_thread("main")
                .spawn_scoped(s, || match vm.vm().main(main, args) {
                    Ok(0) => {}
                    Ok(c) => eprintln!("[kaochbuan] exit code {c}"),
                    Err(Fault::Panic(m) | Fault::Error(m)) => eprintln!("[kaochbuan] stopped: {m}"),
                    Err(Fault::Exit(c)) => eprintln!("[kaochbuan] exit code {c}"),
                })?
                .join()
                .expect("program");
            base::note_profile();
            // The program handled Ctrl-C itself: this is also the end of the watch.
            if let Some(s) = kaochbuan::signal::finish() {
                std::process::exit(128 + s);
            }
            if !o.quiet {
                eprintln!("[kaochbuan] run {} finished in {:.1?}; waiting for a change", turn + 1, start.elapsed());
            }
            drop(state.1.wait_while(state.0.lock().unwrap(), |v| *v == version).unwrap());
            if !vm.vm().rewind() {
                restart("threads of the program are still running");
            }
        }
        unreachable!()
    })
}

/// Can this file be a source of the project?
fn ours(project: &Path, p: &Path) -> bool {
    p.strip_prefix(project)
        .is_ok_and(|p| !p.components().any(|c| matches!(c.as_os_str().to_str(), Some("target" | ".git"))))
}
fn is(p: &Path, extension: &str) -> bool {
    p.extension().is_some_and(|x| x == extension)
}
fn is_c(p: &Path) -> bool {
    p.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| matches!(e, "c" | "h" | "cc" | "cpp" | "cxx" | "hpp" | "S" | "s" | "asm"))
}

fn show(r: &Report, seen: Instant) {
    let what = if r.changed.is_empty() { "no body in use changed".to_owned() } else { r.changed.join(", ") };
    let [a, b, c] = r.times;
    eprintln!(
        "[kaochbuan] reloaded in {:.1?} (sources {a:.1?}, comparison {b:.1?}, translation {c:.1?}{}): {what}",
        seen.elapsed(),
        if r.wide { ", whole workspace" } else { "" }
    );
    for w in &r.warnings {
        eprintln!("[kaochbuan] warning: {w}");
    }
    for (f, m) in &r.broken {
        eprintln!("[kaochbuan] {f} cannot be translated and will panic: {m}");
    }
}
