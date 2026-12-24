//! `kaochbuan run` exécute un projet Cargo sans le compiler ; `kaochbuan watch` recharge aussi ses sources.
mod watch;

use std::{ffi::CString, os::unix::process::CommandExt, path::{Path, PathBuf}, sync::{Condvar, Mutex}, time::Instant};

use anyhow::{Context, bail};
use hir::{Crate, DefWithBody, ModuleDef};
use hir_def::DefWithBodyId;
use ide_db::RootDatabase;
use kaochbuan::{Fault, Machine, project::load, reload::{Report, syntax_error}};

pub struct Options { project: PathBuf, bin: Option<String>, args: Vec<String>, quiet: bool, watch: bool, check: bool, natives: Vec<String> }

fn options() -> anyhow::Result<Options> {
    let usage = "usage : kaochbuan run|watch [--bin <nom>] [--quiet] [--no-check] [--natif <dépendances>] [<projet>] [-- <arguments>]";
    let mut a = std::env::args().skip(1);
    let watch = match a.next().as_deref() { Some("run") => false, Some("watch") => true, _ => bail!(usage) };
    let mut o = Options { project: ".".into(), bin: None, args: vec![], quiet: false, watch, check: true, natives: vec![] };
    while let Some(x) = a.next() {
        match x.as_str() {
            "--" => { o.args = a.collect(); break; }
            "--bin" => o.bin = Some(a.next().context(usage)?),
            "--natif" => o.natives = a.next().context(usage)?.split(',').map(str::to_owned).collect(),
            "--no-check" => o.check = false,
            "--quiet" => o.quiet = true,
            x if x.starts_with('-') => bail!("option inconnue : {x}\n{usage}"),
            x => o.project = x.into(),
        }
    }
    o.project = std::fs::canonicalize(&o.project).with_context(|| o.project.display().to_string())?;
    Ok(o)
}

/// Fonction `main` du binaire demandé, et sa crate.
fn main_of(db: &RootDatabase, bin: Option<&str>) -> anyhow::Result<(hir_def::FunctionId, Crate, String)> {
    let mut found = vec![];
    for krate in Crate::all(db).into_iter().filter(|k| k.origin(db).is_local()) {
        let Some(name) = krate.display_name(db).map(|n| n.to_string()) else { continue };
        if bin.is_some_and(|b| b.replace('-', "_") != name.replace('-', "_")) { continue; }
        for d in krate.root_module(db).declarations(db) {
            if let ModuleDef::Function(f) = d && f.name(db).as_str() == "main" && let Ok(DefWithBodyId::FunctionId(id)) = DefWithBodyId::try_from(DefWithBody::from(f)) { found.push((id, krate, name.clone())); }
        }
    }
    // Les scripts de construction ont aussi un `main`.
    found.retain(|f| !f.2.starts_with("build_script"));
    match found.len() {
        0 => bail!("aucun binaire{}", bin.map(|b| format!(" nommé {b}")).unwrap_or_default()),
        1 => Ok(found.remove(0)),
        _ => bail!("plusieurs binaires, choisissez avec --bin : {}", found.iter().map(|f| f.2.as_str()).collect::<Vec<_>>().join(", ")),
    }
}

/// Rouvre le programme depuis zéro, à la place de ce processus.
fn restart(why: &str) -> ! {
    eprintln!("[kaochbuan] redémarrage : {why}");
    let e = std::process::Command::new(std::env::current_exe().expect("exécutable courant")).args(std::env::args_os().skip(1)).exec();
    eprintln!("[kaochbuan] redémarrage impossible : {e}");
    std::process::exit(1)
}

fn main() -> anyhow::Result<()> {
    let o = options()?;
    // rust-analyzer est récursif : grande pile.
    let code = std::thread::Builder::new().name("main".into()).stack_size(1 << 30).spawn(move || run(o))?.join().expect("thread principal")?;
    std::process::exit(code)
}

fn run(o: Options) -> anyhow::Result<i32> {
    let t = Instant::now();
    let (db, vfs, macros) = load(&o.project)?;
    if !o.quiet { eprintln!("[kaochbuan] projet chargé en {:.1?}", t.elapsed()); }
    // La base vit autant que le processus, et ne change que par `Machine::reload`.
    let db: *mut RootDatabase = Box::into_raw(Box::new(db));
    std::mem::forget(macros);
    let shared: &'static RootDatabase = unsafe { &*db };
    let (main, krate, name) = hir::attach_db(shared, || main_of(shared, o.bin.as_deref()))?;
    let args = std::iter::once(name).chain(o.args.iter().cloned()).map(CString::new).collect::<Result<Vec<_>, _>>()?;
    let bin = args[0].to_str()?.to_owned();
    let vm = Machine::new(shared, krate.into()).with_natives(&o.project, &bin, &o.natives).map_err(anyhow::Error::msg)?;
    if !o.watch {
        return match vm.main(main, &args) { Ok(code) => Ok(code), Err(e) => bail!("{e:?}") };
    }
    watch(&o, db, vfs, vm.live(), main, &args)
}

/// Le verrou de la machine protège tout ce qu'elle partage entre threads.
struct Shared(*const Machine<'static>, *mut RootDatabase);
unsafe impl Sync for Shared {}
unsafe impl Send for Shared {}
impl Shared { fn vm(&self) -> &Machine<'static> { unsafe { &*self.0 } } }

fn watch(o: &Options, db: *mut RootDatabase, vfs: vfs::Vfs, vm: Box<Machine<'static>>, main: hir_def::FunctionId, args: &[CString]) -> anyhow::Result<i32> {
    let vm = Shared(Box::leak(vm), db);
    let ours = |p: &Path| p.strip_prefix(&o.project).is_ok_and(|p| !p.components().any(|c| matches!(c.as_os_str().to_str(), Some("target" | ".git"))));
    let known: std::collections::HashMap<PathBuf, vfs::FileId> = vfs.iter().filter_map(|(f, p)| Some((PathBuf::from(p.as_path()?.to_string()), f))).filter(|(p, _)| ours(p)).collect();
    let mut dirs: Vec<PathBuf> = known.keys().filter_map(|p| p.parent().map(Path::to_owned)).collect();
    dirs.push(o.project.clone());
    dirs.sort();
    // Un dossier est surveillé avec ses sous-dossiers.
    let dirs = dirs.into_iter().fold(vec![], |mut v: Vec<PathBuf>, d| { if d != o.project && v.last().is_none_or(|l| !d.starts_with(l)) { v.push(d); } v });
    let mut sources = watch::Sources::new(&o.project, &dirs, o.check)?;

    // Numéro de version, et vrai pendant que `main` tourne.
    let state = (Mutex::new((0u64, true)), Condvar::new());
    std::thread::scope(|s| {
        let (vm, state, known) = (&vm, &state, &known);
        std::thread::Builder::new().name("rechargement".into()).stack_size(1 << 30).spawn_scoped(s, move || loop {
            let (paths, seen) = sources.next(|p| p.extension().is_some_and(|e| e == "rs" || e == "toml") && ours(p));
            let mut files = vec![];
            for p in paths {
                let text = std::fs::read_to_string(&p);
                match (known.get(&p), text) {
                    (Some(_), Ok(_)) if p.extension().is_some_and(|e| e == "toml") => restart(&format!("{} a changé", p.display())),
                    (Some(f), Ok(text)) => files.push((*f, p, text)),
                    // Beaucoup d'éditeurs remplacent le fichier : il peut manquer un instant.
                    (Some(_), Err(_)) => {}
                    (None, Ok(_)) if p.file_name().is_some_and(|n| n == "Cargo.toml") => restart(&format!("{} a changé", p.display())),
                    (None, Ok(_)) if p.extension().is_some_and(|e| e == "rs") => restart(&format!("nouveau fichier {}", p.display())),
                    _ => {}
                }
            }
            // Fichier à moitié écrit : la version précédente continue.
            if let Some((p, (line, m))) = files.iter().find_map(|(_, p, t)| Some((p, syntax_error(t)?))) { eprintln!("[kaochbuan] {}:{line} : {m} ; la version précédente continue", p.display()); continue; }
            let files: Vec<_> = files.into_iter().map(|(f, _, t)| (f, t)).collect();
            if files.is_empty() { continue; }
            let report = loop {
                match unsafe { vm.vm().reload(vm.1, &files) } { Some(r) => break r, None => std::thread::sleep(std::time::Duration::from_micros(200)) }
            };
            if let Some(why) = &report.restart { restart(why); }
            show(&report, seen);
            let mut st = state.0.lock().unwrap();
            st.0 += 1;
            state.1.notify_all();
        })?;
        // Chaque exécution a son thread : ses `thread_local!` repartent de zéro.
        for turn in 0.. {
            let start = Instant::now();
            let version = { let mut st = state.0.lock().unwrap(); st.1 = true; st.0 };
            std::thread::Builder::new().name("main".into()).stack_size(1 << 30).spawn_scoped(s, || match vm.vm().main(main, args) {
                Ok(0) => {}
                Ok(c) => eprintln!("[kaochbuan] code de sortie {c}"),
                Err(Fault::Panic(m) | Fault::Error(m)) => eprintln!("[kaochbuan] arrêt : {m}"),
                Err(Fault::Exit(c)) => eprintln!("[kaochbuan] code de sortie {c}"),
            })?.join().expect("programme");
            if !o.quiet { eprintln!("[kaochbuan] exécution {} terminée en {:.1?} ; en attente d'une modification", turn + 1, start.elapsed()); }
            let mut st = state.0.lock().unwrap();
            st.1 = false;
            while st.0 == version { st = state.1.wait(st).unwrap(); }
            drop(st);
            if !vm.vm().rewind() { restart("des threads du programme tournent encore"); }
        }
        unreachable!()
    })
}

fn show(r: &Report, seen: Instant) {
    let what = if r.changed.is_empty() { "aucun corps utilisé n'a changé".to_owned() } else { r.changed.join(", ") };
    let [a, b, c] = r.times;
    eprintln!("[kaochbuan] rechargé en {:.1?} (sources {a:.1?}, comparaison {b:.1?}, traduction {c:.1?}{}) : {what}", seen.elapsed(), if r.wide { ", tout le workspace" } else { "" });
    for w in &r.warnings { eprintln!("[kaochbuan] attention : {w}"); }
    for (f, m) in &r.broken { eprintln!("[kaochbuan] {f} ne se traduit pas et paniquera : {m}"); }
}
