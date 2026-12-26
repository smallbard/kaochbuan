//! `kaochbuan run` exécute un projet Cargo sans le compiler ; `kaochbuan watch` recharge aussi ses sources.
//! Avec `--service`, le programme vient d'un service commun à tous les projets (ADR 0002).
mod base;
mod client;
mod memory;
mod service;
mod watch;
mod wire;

use std::{collections::{BTreeSet, HashMap}, ffi::CString, os::unix::process::CommandExt, path::{Path, PathBuf}, panic::AssertUnwindSafe, sync::{Condvar, Mutex}, time::{Duration, Instant}};

use anyhow::{Context, bail};
use hir::{Crate, DefWithBody, ModuleDef};
use hir_def::DefWithBodyId;
use ide_db::RootDatabase;
use kaochbuan::{Fault, Machine, included, project::{Front, load}, reload::{Edit, Report, syntax_error}};

pub struct Options { project: PathBuf, bin: Option<String>, args: Vec<String>, quiet: bool, watch: bool, check: bool, eco: bool, service: bool, natives: Vec<String> }

fn options(a: &[String]) -> anyhow::Result<Options> {
    let usage = "usage : kaochbuan run|watch [--bin <nom>] [--quiet] [--no-check] [--service | [--eco] [--natif <dépendances>]] [<projet>] [-- <arguments>]\n        kaochbuan list|stop";
    let mut a = a.iter().cloned();
    let watch = match a.next().as_deref() { Some("run") => false, Some("watch") => true, _ => bail!(usage) };
    let mut o = Options { project: ".".into(), bin: None, args: vec![], quiet: false, watch, check: true, eco: false, service: std::env::var_os("KAO_SERVICE").is_some_and(|v| v == "1"), natives: vec![] };
    while let Some(x) = a.next() {
        match x.as_str() {
            "--" => { o.args = a.collect(); break; }
            "--bin" => o.bin = Some(a.next().context(usage)?),
            "--natif" => o.natives = a.next().context(usage)?.split(',').map(str::to_owned).collect(),
            "--service" => o.service = true,
            "--no-check" => o.check = false,
            "--eco" => o.eco = true,
            "--quiet" => o.quiet = true,
            x if x.starts_with('-') => bail!("option inconnue : {x}\n{usage}"),
            x => o.project = x.into(),
        }
    }
    if o.service && o.eco { bail!("--eco ne marche pas avec --service : le projet n'y est chargé qu'une fois") }
    if o.service && !o.natives.is_empty() { bail!("--natif ne marche pas encore avec --service"); }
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
    // Dans une session, c'est le client qui redemande le programme.
    base::again(why);
    eprintln!("[kaochbuan] redémarrage : {why}");
    let e = std::process::Command::new(std::env::current_exe().expect("exécutable courant")).args(std::env::args_os().skip(1)).exec();
    eprintln!("[kaochbuan] redémarrage impossible : {e}");
    std::process::exit(1)
}

fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("service") => return service::main(),
        Some("list" | "stop") => std::process::exit(client::ask(&args[0])?),
        // Lancé par le service.
        Some("base") => { std::thread::Builder::new().name("main".into()).stack_size(1 << 30).spawn(base::main)?.join().expect("base")?; return Ok(()); }
        _ => {}
    }
    let o = options(&args)?;
    if o.service { std::process::exit(client::run(&o, &args)?); }
    // rust-analyzer est récursif : grande pile.
    let code = std::thread::Builder::new().name("main".into()).stack_size(1 << 30).spawn(move || run(o))?.join().expect("thread principal")?;
    std::process::exit(code)
}

fn argv(name: String, o: &Options) -> anyhow::Result<Vec<CString>> { Ok(std::iter::once(name).chain(o.args.iter().cloned()).map(CString::new).collect::<Result<_, _>>()?) }

fn run(o: Options) -> anyhow::Result<i32> {
    let t = Instant::now();
    let Front { mut db, vfs, .. } = load(&o.project)?;
    if o.eco { kaochbuan::memory::resolve(&mut db, o.bin.as_deref()); } else { kaochbuan::names::resolve(&db, o.bin.as_deref()); }
    if !o.quiet { eprintln!("[kaochbuan] projet chargé en {:.1?}", t.elapsed()); }
    // La base vit autant que le processus, et ne change que par `Machine::reload`.
    let db: *mut RootDatabase = Box::into_raw(Box::new(db));
    let shared: &'static RootDatabase = unsafe { &*db };
    let (main, krate, name) = hir::attach_db(shared, || main_of(shared, o.bin.as_deref()))?;
    let args = argv(name, &o)?;
    let bin = args[0].to_str()?.to_owned();
    let vm = Machine::new(shared, krate.into()).with_libs(&o.project).with_natives(&o.project, &bin, &o.natives).map_err(anyhow::Error::msg)?;
    let vm = if o.eco { unsafe { vm.with_economy(db) } } else { vm };
    if !o.watch {
        // La fin du programme n'attend pas le ménage : la machine reste valable jusqu'au bout.
        let vm: &'static Machine<'static> = Box::leak(vm);
        let shared = Shared(vm, db);
        std::thread::Builder::new().name("ménage".into()).stack_size(1 << 30).spawn(move || { let s = shared; unsafe { s.vm().keep_tidy(s.1) } })?;
        return match vm.main(main, &args) { Ok(code) => Ok(code), Err(e) => bail!("{e:?}") };
    }
    let mut vfs = vfs;
    watch(&o, db, &mut vfs, Box::leak(vm.live()), main, &args)
}

/// Fichier connu ou non, son chemin et son nouveau texte, `None` s'il n'existe plus.
type File = (Option<vfs::FileId>, PathBuf, Option<String>);
/// Prépare ces modifications pour la machine, et met à jour les fichiers connus.
fn edits(vfs: &mut vfs::Vfs, known: &mut HashMap<PathBuf, vfs::FileId>, files: Vec<File>) -> Vec<Edit> {
    let mut edits = vec![];
    for (id, p, text) in files {
        let Some(path) = kaochbuan::project::logical(&p).to_str().map(|p| vfs::VfsPath::new_real_path(p.to_owned())) else { continue };
        let near = known.iter().max_by_key(|(k, _)| k.components().zip(p.components()).take_while(|(a, b)| a == b).count()).map(|k| *k.1);
        if id.is_none() || text.is_none() {
            vfs.set_file_contents(path.clone(), text.as_ref().map(|t| t.clone().into_bytes()));
            vfs.take_changes();
        }
        match (id, text) {
            (Some(file), None) => { known.remove(&p); edits.push(Edit { file, text: None, new: None }); }
            (Some(file), text) => edits.push(Edit { file, text, new: None }),
            (None, text) => if let (Some((file, _)), Some(near)) = (vfs.file_id(&path), near) { known.insert(p, file); edits.push(Edit { file, text, new: Some((path, near)) }); },
        }
    }
    edits
}

/// Le verrou de la machine protège tout ce qu'elle partage entre threads.
struct Shared(*const Machine<'static>, *mut RootDatabase);
unsafe impl Sync for Shared {}
unsafe impl Send for Shared {}
impl Shared { fn vm(&self) -> &Machine<'static> { unsafe { &*self.0 } } }

fn watch(o: &Options, db: *mut RootDatabase, vfs: &mut vfs::Vfs, vm: *const Machine<'static>, main: hir_def::FunctionId, args: &[CString]) -> anyhow::Result<i32> {
    let vm = Shared(vm, db);
    let ours = |p: &Path| p.strip_prefix(&o.project).is_ok_and(|p| !p.components().any(|c| matches!(c.as_os_str().to_str(), Some("target" | ".git"))));
    let mut known: HashMap<PathBuf, vfs::FileId> = vfs.iter().filter_map(|(f, p)| Some((kaochbuan::project::real(p.as_path()?.as_ref()), f))).filter(|(p, f)| ours(p) && vfs.exists(*f)).collect();
    let mut dirs: Vec<PathBuf> = known.keys().filter_map(|p| p.parent().map(Path::to_owned)).collect();
    dirs.extend(std::fs::read_dir(&o.project)?.flatten().map(|e| e.path()).filter(|p| p.is_dir() && !watch::skipped(p)));
    dirs.sort();
    // Un dossier est surveillé avec ses sous-dossiers.
    let dirs = dirs.into_iter().fold(vec![], |mut v: Vec<PathBuf>, d| { if d != o.project && v.last().is_none_or(|l| !d.starts_with(l)) { v.push(d); } v });
    let mut sources = watch::Sources::new(&o.project, &dirs, o.check)?;

    // Numéro de version, et vrai pendant que `main` tourne.
    let state = (Mutex::new((0u64, true)), Condvar::new());
    std::thread::scope(|s| {
        let (vm, state) = (&vm, &state);
        std::thread::Builder::new().name("rechargement".into()).stack_size(1 << 30).spawn_scoped(s, move || { let mut todo = BTreeSet::new(); loop {
            let is = |p: &Path, e: &str| p.extension().is_some_and(|x| x == e);
            let (paths, seen) = sources.next(|p| ours(p) && !(p.is_dir() && watch::skipped(p)) && (is_c(p) || included(p) || is(p, "rs") || is(p, "toml") || p.is_dir() || known.keys().any(|k| k.starts_with(p))));
            // Cargo refera la bibliothèque au prochain chargement ; celle qui est chargée ne se remplace pas.
            if let Some(p) = paths.iter().find(|p| p.file_name().is_some_and(|n| n == "build.rs") && known.contains_key(*p) || is_c(p) && vm.vm().uses_c() || included(p)) { restart(&format!("{} a changé", p.display())); }
            for p in paths {
                // Un dossier créé, déplacé ou supprimé ne signale pas toujours ses fichiers.
                if p.is_dir() { sources_in(&p, &mut |f| if ours(&f) && !known.contains_key(&f) { todo.insert(f); }); }
                else if is(&p, "rs") || is(&p, "toml") { todo.insert(p); }
                else { todo.extend(known.keys().filter(|k| k.starts_with(&p) && !k.exists()).cloned()); }
            }
            // Beaucoup d'éditeurs remplacent le fichier : il peut manquer un instant.
            if todo.iter().any(|p| known.contains_key(p) && !p.exists()) { std::thread::sleep(Duration::from_millis(20)); }
            let mut files = vec![];
            for p in &todo {
                let text = std::fs::read_to_string(p);
                match (known.get(p), text) {
                    (Some(_), Ok(_)) if is(p, "toml") => restart(&format!("{} a changé", p.display())),
                    (None, Ok(_)) if p.file_name().is_some_and(|n| n == "Cargo.toml") => restart(&format!("{} a changé", p.display())),
                    (known, Ok(text)) if is(p, "rs") => files.push((known.copied(), p.clone(), Some(text))),
                    (Some(f), Err(e)) if is(p, "rs") && e.kind() == std::io::ErrorKind::NotFound => files.push((Some(*f), p.clone(), None)),
                    _ => {}
                }
            }
            // Fichier à moitié écrit : la version précédente continue, et tout sera repris à la prochaine fois.
            if let Some((p, (line, m))) = files.iter().find_map(|(_, p, t)| Some((p, syntax_error(t.as_deref()?)?))) { eprintln!("[kaochbuan] {}:{line} : {m} ; la version précédente continue", p.display()); continue; }
            todo.clear();
            let edits = edits(vfs, &mut known, files);
            if edits.is_empty() { continue; }
            let report = loop {
                // Un changement que rust-analyzer ou nous n'avons pas su suivre : on repart de zéro.
                match std::panic::catch_unwind(AssertUnwindSafe(|| unsafe { vm.vm().reload(vm.1, &edits) })) {
                    Ok(Some(r)) => break r,
                    Ok(None) => std::thread::sleep(Duration::from_micros(200)),
                    Err(_) => restart("ce changement ne peut pas être appliqué à chaud"),
                }
            };
            if let Some(why) = &report.restart { restart(why); }
            if report.gone.contains(&main) { restart("`main` a été supprimée ou renommée"); }
            if report.idle { for w in &report.warnings { eprintln!("[kaochbuan] {w}"); } continue; }
            show(&report, seen);
            let mut st = state.0.lock().unwrap();
            st.0 += 1;
            state.1.notify_all();
        } })?;
        // Une fois le programme lancé, le chargement laisse beaucoup de mémoire inutile : un tiers sur ripgrep.
        // Une session d'une base préparée n'a rien à rendre, et ce ménage y recopierait de la mémoire commune.
        if !memory::separated() { std::thread::Builder::new().name("ménage".into()).stack_size(1 << 30).spawn_scoped(s, move || unsafe { vm.vm().keep_tidy(vm.1) })?; }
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
            base::note_profile();
            // Le programme a géré lui-même Ctrl-C : c'est aussi la fin de la surveillance.
            if let Some(s) = kaochbuan::signal::finish() { std::process::exit(128 + s); }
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

fn is_c(p: &Path) -> bool { p.extension().and_then(|e| e.to_str()).is_some_and(|e| matches!(e, "c" | "h" | "cc" | "cpp" | "cxx" | "hpp" | "S" | "s" | "asm")) }

/// Fichiers Rust d'un dossier et de ses sous-dossiers.
fn sources_in(dir: &Path, f: &mut dyn FnMut(PathBuf)) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        match e.file_type() { Ok(t) if t.is_dir() => sources_in(&p, f), Ok(_) if p.extension().is_some_and(|e| e == "rs") => f(p), _ => {} }
    }
}

fn show(r: &Report, seen: Instant) {
    let what = if r.changed.is_empty() { "aucun corps utilisé n'a changé".to_owned() } else { r.changed.join(", ") };
    let [a, b, c] = r.times;
    eprintln!("[kaochbuan] rechargé en {:.1?} (sources {a:.1?}, comparaison {b:.1?}, traduction {c:.1?}{}) : {what}", seen.elapsed(), if r.wide { ", tout le workspace" } else { "" });
    for w in &r.warnings { eprintln!("[kaochbuan] attention : {w}"); }
    for (f, m) in &r.broken { eprintln!("[kaochbuan] {f} ne se traduit pas et paniquera : {m}"); }
}
