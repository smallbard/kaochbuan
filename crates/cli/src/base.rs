//! Une base garde un projet analysé et traduit, et crée par `fork` une session pour chaque programme demandé.
//!
//! Elle n'a qu'un thread au moment du `fork`, car lui seul existera dans la session, et n'exécute jamais le programme.
//! Une demande qui vient de son propre dossier la met à jour ; pour un autre worktree, c'est la session qui s'adapte.
use std::{collections::{BTreeMap, HashMap, HashSet}, hash::{DefaultHasher, Hash, Hasher}, os::{fd::{AsRawFd, FromRawFd, OwnedFd}, unix::{ffi::OsStringExt, net::UnixStream}}, panic::AssertUnwindSafe, path::{Path, PathBuf}, sync::OnceLock, time::{Duration, Instant}};

use anyhow::{Context, bail};
use hir_def::FunctionId;
use ide_db::RootDatabase;
use kaochbuan::{Machine, project::{Front, cache, alias, all_included, digest, fix, logical, moved, real}};

use crate::{argv, edits, main_of, options, service::{env_of, idle, key, tree}, watch, wire::{receive, say, wait}};

/// Le client, dans une session.
static CLIENT: OnceLock<UnixStream> = OnceLock::new();
/// Dans une session, demande au client de relancer le programme ; ne revient pas. Ailleurs, sans effet.
pub fn again(why: &str) { if let Some(c) = CLIENT.get() { say(c, &format!("again {why}")); unsafe { libc::_exit(0) } } }

/// Ce qui, hors des sources Rust, décide de l'analyse.
#[derive(PartialEq, Default)]
struct Shape {
    /// Manifestes, configuration de Cargo, et fichiers des paquets qui ont un script de construction.
    cargo: BTreeMap<PathBuf, u64>,
    env: u64,
    /// Autres fichiers de chaque paquet, qu'une macro peut lire.
    data: BTreeMap<PathBuf, u64>,
}
impl Shape {
    /// `f` est chargé depuis le dépôt `from` ; on regarde les mêmes paquets dans `to`.
    fn of(f: &Front, from: &Path, to: &Path, env: &[(std::ffi::OsString, std::ffi::OsString)]) -> Shape {
        let mut s = Shape::default();
        let read = |p: &Path| std::fs::read(p).ok().map(|b| digest(&b));
        let place = |p: &Path| moved(p, from, to).unwrap_or_else(|| p.to_owned());
        let short = |p: &Path| p.strip_prefix(to).unwrap_or(p).to_owned();
        for d in place(&f.workspace).ancestors().take_while(|d| d.starts_with(to)) {
            for n in ["Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml", ".cargo/config", ".cargo/config.toml"] { let p = d.join(n); if let Some(h) = read(&p) { s.cargo.insert(short(&p), h); } }
        }
        for (dir, scripted) in &f.packages {
            let dir = place(dir);
            for n in ["Cargo.toml", "build.rs"] { let p = dir.join(n); if let Some(h) = read(&p) { s.cargo.insert(short(&p), h); } }
            let mut h = DefaultHasher::new();
            others(&dir, &dir, &mut h);
            let h = h.finish();
            if *scripted { s.cargo.insert(short(&dir), h); }
            s.data.insert(short(&dir), h);
        }
        let mut h = DefaultHasher::new();
        let mut env: Vec<_> = env.iter().filter(|(k, _)| k.to_str().is_some_and(|k| ["CARGO", "RUST", "CC", "CXX", "AR", "PKG_CONFIG", "KAO_CACHE", "PATH"].iter().any(|p| k.starts_with(p)) || k.ends_with("FLAGS"))).collect();
        env.sort();
        env.hash(&mut h);
        s.env = h.finish();
        s
    }
}
/// Résume les fichiers d'un paquet autres que Rust, sans entrer dans les paquets qu'il contient.
fn others(root: &Path, dir: &Path, h: &mut DefaultHasher) {
    let mut all: Vec<_> = std::fs::read_dir(dir).into_iter().flatten().flatten().collect();
    all.sort_by_key(|e| e.file_name());
    for e in all {
        let p = e.path();
        let Ok(t) = e.file_type() else { continue };
        if t.is_dir() { if !watch::skipped(&p) && !p.join("Cargo.toml").exists() { others(root, &p, h); } continue; }
        if p.extension().is_some_and(|x| x == "rs") || matches!(e.file_name().to_str(), Some("Cargo.toml" | "Cargo.lock" | ".git")) { continue; }
        p.strip_prefix(root).ok().hash(h);
        let Ok(m) = std::fs::metadata(&p) else { continue };
        m.len().hash(h);
        // Trop gros pour être lu à chaque fois : la date suffit, au pire on refait des macros pour rien.
        if m.len() > 1 << 20 { m.modified().ok().hash(h); } else if m.is_file() { std::fs::read(&p).map(|b| digest(&b)).ok().hash(h); }
    }
}

struct World { front: *mut Front, vm: *mut Machine<'static>, main: FunctionId, krate: hir::Crate, project: PathBuf, top: PathBuf, shape: Shape }
impl World {
    fn load(project: &Path, bin: Option<&str>, env: &[(std::ffi::OsString, std::ffi::OsString)]) -> anyhow::Result<World> {
        let front = Box::into_raw(Box::new(kaochbuan::project::load(project)?));
        // La base de rust-analyzer vit autant que le processus, et ne change que quand aucun programme ne tourne.
        let db: &'static RootDatabase = unsafe { &(*front).db };
        kaochbuan::names::resolve(db, bin);
        let (main, krate, _) = hir::attach_db(db, || main_of(db, bin))?;
        let vm = Box::into_raw(Machine::new(db, krate.into()).live());
        let top = tree(project).0;
        let shape = Shape::of(unsafe { &*front }, &top, &top, env);
        Ok(World { front, vm, main, krate, project: project.to_owned(), top, shape })
    }
    fn front(&mut self) -> &mut Front { unsafe { &mut *self.front } }
    fn db(&self) -> &'static RootDatabase { unsafe { &(*self.front).db } }

    /// État du disque dans ce dépôt, par défaut celui de la base.
    fn look(&self, to: Option<&Path>, env: &[(std::ffi::OsString, std::ffi::OsString)]) -> Shape { Shape::of(unsafe { &*self.front }, &self.top, to.unwrap_or(&self.top), env) }
    /// Recharge le graphe des crates, en gardant celles qui n'ont pas changé. Si `alias` est en place, `project` est un autre
    /// worktree, et ses fichiers prennent l'identité de ceux de la base.
    fn open(&mut self, project: &Path, bin: Option<&str>, shape: &Shape, moved: bool) -> anyhow::Result<()> {
        let data = self.other_data(shape);
        self.front().open(project)?;
        self.project = project.to_owned();
        if !moved { self.top = tree(project).0; }
        // Avant de résoudre les noms : changer l'environnement d'une crate oblige à les résoudre de nouveau.
        let mut lost = self.front().refresh_macros(&data, moved).into_iter().collect::<HashSet<_>>();
        kaochbuan::names::resolve(self.db(), bin);
        let (main, krate, _) = hir::attach_db(self.db(), || main_of(self.db(), bin))?;
        (self.main, self.krate) = (main, krate);
        crate::memory::trim();
        lost.extend(hir::Crate::all(self.db()).into_iter().map(base_db::Crate::from).filter(|k| !unsafe { &*self.front }.kept.contains(k)));
        let kept = self.front().without(&lost);
        self.switch(&kept);
        if moved { unsafe { (*self.vm).relocate(); } }
        Ok(())
    }
    /// Paquets dont les fichiers autres que Rust ont changé.
    fn other_data(&self, shape: &Shape) -> HashSet<PathBuf> { shape.data.iter().filter(|(p, h)| self.shape.data.get(*p) != Some(h)).map(|(p, _)| self.top.join(p)).collect() }
    fn switch(&mut self, kept: &HashSet<base_db::Crate>) { hir::attach_db(self.db(), || unsafe { (*self.vm).switch(&self.project, self.krate.into(), kept) }) }

    /// Fichiers Rust dont le contenu n'est plus celui de la base.
    fn changes(&mut self) -> Vec<(Option<vfs::FileId>, PathBuf, Option<String>)> {
        let f = unsafe { &*self.front };
        let mut dirs = f.local.clone();
        dirs.sort();
        let dirs = dirs.into_iter().fold(vec![], |mut v: Vec<PathBuf>, d| { if v.last().is_none_or(|l| !d.starts_with(l)) { v.push(d); } v });
        let ours = |p: &Path| p.extension().is_some_and(|e| e == "rs") && dirs.iter().any(|d| p.starts_with(d));
        let known: HashMap<PathBuf, vfs::FileId> = f.vfs.iter().filter(|(id, _)| f.vfs.exists(*id)).filter_map(|(id, p)| Some((PathBuf::from(p.as_path()?.as_str()), id))).filter(|(p, _)| ours(p)).collect();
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
        for d in &dirs { rust_files(&real(d), &mut |p| if !known.contains_key(&logical(&p)) && let Ok(t) = std::fs::read_to_string(&p) { out.push((None, p, Some(t))); }); }
        out
    }
    /// Suit l'état du disque, là où `alias` mène, sans relire le graphe des crates.
    /// Faux si rien n'a changé.
    fn update(&mut self, shape: &Shape, moved: bool) -> bool {
        let files = self.changes();
        let db = unsafe { &raw mut (*self.front).db };
        let mut known: HashMap<PathBuf, vfs::FileId> = self.front().vfs.iter().filter_map(|(f, p)| Some((real(p.as_path()?.as_ref()), f))).collect();
        let edits = edits(&mut self.front().vfs, &mut known, files);
        let mut touched = HashSet::new();
        let mut any = !edits.is_empty();
        if !edits.is_empty() {
            let ids: Vec<_> = edits.iter().map(|e| e.file).collect();
            let r = unsafe { (*self.vm).reload(db, &edits) }.expect("aucune traduction en cours");
            if r.restart.is_some() { touched = self.front().crates_of(&ids); if touched.is_empty() { touched = self.front().locals(); } }
        }
        let data = self.other_data(shape);
        touched.extend(self.front().refresh_macros(&data, moved));
        any |= !touched.is_empty();
        // Seules ces crates et celles qui s'en servent sont à retraduire.
        if !touched.is_empty() {
            let bin = self.krate.display_name(self.db()).map(|n| n.to_string());
            kaochbuan::names::resolve(self.db(), bin.as_deref());
            let kept = self.front().without(&touched);
            self.switch(&kept);
        }
        if moved { unsafe { (*self.vm).relocate(); } }
        any
    }
    /// Recharge une source, puis la remet : les tables de suivi se remplissent et l'analyse superflue s'en va ici, une
    /// fois pour toutes, au lieu de le faire dans chaque session.
    fn rehearse(&self) {
        use base_db::SourceDatabase;
        let db = unsafe { &raw mut (*self.front).db };
        let file = self.krate.root_file(self.db());
        let text = self.db().file_text(file).text(self.db()).to_string();
        for t in [format!("{text}\n"), text] {
            unsafe { (*self.vm).reload(db, &[kaochbuan::reload::Edit { file, text: Some(t), new: None }]); (*self.vm).tidy(db); }
        }
        eprintln!("[base] {} prête : {} Mo après ménage", self.project.display(), crate::service::rss(std::process::id()));
    }
    /// Où les sessions de tous les worktrees notent les fonctions qui servent à ce programme.
    fn profile_path(&self) -> PathBuf {
        let bin = self.krate.display_name(self.db()).map(|n| n.to_string()).unwrap_or_default();
        cache().join("profils").join(format!("{:016x}", digest(key(&self.project).join(bin).as_os_str().as_encoded_bytes())))
    }
    fn profile(&self) -> Option<HashSet<u64>> { Some(std::fs::read(self.profile_path()).ok()?.chunks_exact(8).map(|b| u64::from_ne_bytes(b.try_into().unwrap())).collect()) }
    fn prepare(&self, budget: Duration, tried: &mut HashSet<usize>) -> bool { unsafe { (*self.vm).prepare(self.main, budget, &self.profile().unwrap_or_default(), tried) } }
    fn included_changed(&self) -> bool { all_included().iter().any(|(p, h)| digest(&std::fs::read(real(p)).unwrap_or_default()) != *h) }
}
fn rust_files(dir: &Path, f: &mut dyn FnMut(PathBuf)) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        match e.file_type() { Ok(t) if t.is_dir() => if !watch::skipped(&p) { rust_files(&p, f) }, Ok(_) if p.extension().is_some_and(|e| e == "rs") => f(p), _ => {} }
    }
}

/// Note ce qui a servi au programme de cette session.
struct Profile { vm: *const Machine<'static>, path: PathBuf }
unsafe impl Send for Profile {}
unsafe impl Sync for Profile {}
static PROFILE: OnceLock<Profile> = OnceLock::new();
/// Ajoute au profil les fonctions qui ont servi. Hors d'une session, sans effet.
pub fn note_profile() {
    let Some(p) = PROFILE.get() else { return };
    let old = std::fs::read(&p.path).unwrap_or_default();
    let mut all: Vec<u64> = old.chunks_exact(8).map(|b| u64::from_ne_bytes(b.try_into().unwrap())).chain(unsafe { (*p.vm).used() }).collect();
    all.sort();
    all.dedup();
    if all.len() * 8 == old.len() { return; }
    let new = p.path.with_extension(std::process::id().to_string());
    let _ = p.path.parent().map(std::fs::create_dir_all);
    if std::fs::write(&new, all.iter().flat_map(|n| n.to_ne_bytes()).collect::<Vec<_>>()).is_ok() { let _ = std::fs::rename(&new, &p.path); }
}

struct Session { pid: libc::pid_t, end: OwnedFd, client: UnixStream }

pub fn main() -> anyhow::Result<()> {
    // Le canal du service, passé comme entrée standard. Le programme n'en hérite pas.
    let control = unsafe { let f = libc::fcntl(0, libc::F_DUPFD_CLOEXEC, 3); let n = libc::open(c"/dev/null".as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC); libc::dup2(n, 0); libc::close(n); UnixStream::from_raw_fd(f) };
    let mut control = Some(control);
    let mut world: Option<World> = None;
    let mut sessions: Vec<Session> = vec![];
    // Traduction d'avance : ce qui a été vu, tant qu'il en reste.
    let mut todo: Option<HashSet<usize>> = None;
    let mut settled = false;
    loop {
        let fds: Vec<_> = control.iter().map(AsRawFd::as_raw_fd).chain(sessions.iter().map(|s| s.end.as_raw_fd())).collect();
        if fds.is_empty() { return Ok(()); }
        let delay = if todo.is_some() { Some(if world.as_ref().is_some_and(|w| w.profile().is_some()) { Duration::ZERO } else { Duration::from_millis(300) }) } else { sessions.is_empty().then(idle) };
        let ready = wait(&fds, delay);
        if ready.is_empty() {
            let (Some(tried), Some(w)) = (&mut todo, &world) else { return Ok(()) };
            // Rien à préparer tant qu'aucun programme n'a dit ce qui lui sert.
            if w.profile().is_none() { if sessions.is_empty() { todo = None; } continue; }
            if w.prepare(Duration::from_millis(50), tried) { if !settled { w.rehearse(); } (settled, todo) = (true, None); }
            continue;
        }
        sessions.retain(|s| if ready.contains(&s.end.as_raw_fd()) { finish(s); false } else { true });
        let Some(c) = control.as_ref().filter(|c| ready.contains(&c.as_raw_fd())) else { continue };
        let Ok(Some((fields, mut fds))) = receive(c) else { control = None; todo = None; continue };
        if fds.len() != 4 { continue; }
        let client = UnixStream::from(fds.remove(0));
        match request(&mut world, &fields) {
            Ok(Next::Fork { fresh }) => {
                if fresh { todo = Some(HashSet::new()); }
                // Quand on sait ce qui servira, autant le faire ici : la session en aurait besoin tout de suite.
                if fresh && !settled && let (Some(tried), Some(w)) = (&mut todo, &world) && w.profile().is_some() && w.prepare(Duration::from_secs(10), tried) {
                    w.rehearse();
                    (settled, todo) = (true, None);
                }
                kaochbuan::settle();
                alone();
                let pid = unsafe { libc::fork() };
                if pid == 0 {
                    // Une base pas encore préparée va changer de toute façon : autant se servir de ses trous.
                    if settled { crate::memory::separate(); }
                    // Sans cela, la fin des autres programmes ne serait jamais vue.
                    drop((control, sessions));
                    let w = world.as_mut().expect("projet chargé");
                    let code = std::panic::catch_unwind(AssertUnwindSafe(|| session(w, &fields, fds, client)));
                    match code { Ok(Ok(c)) => std::process::exit(c), Ok(Err(e)) => eprintln!("Error: {e:?}"), Err(_) => {} }
                    std::process::exit(1);
                }
                let end = if pid > 0 { unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) as i32 } } else { -1 };
                if end < 0 { say(&client, &format!("error création de la session : {}", std::io::Error::last_os_error())); continue; }
                unsafe { libc::fcntl(end, libc::F_SETFD, libc::FD_CLOEXEC); }
                sessions.push(Session { pid, end: unsafe { OwnedFd::from_raw_fd(end) }, client });
            }
            // Ce que la base a lu n'est plus vrai et ne se corrige pas : une neuve la remplace.
            Ok(Next::Retire) => { control = None; todo = None; say(&client, "again"); }
            Err(e) => say(&client, &format!("error {e:?}")),
        }
    }
}
fn finish(s: &Session) {
    let mut st = 0;
    unsafe { libc::waitpid(s.pid, &mut st, 0); }
    say(&s.client, &if libc::WIFSIGNALED(st) { format!("signal {}", libc::WTERMSIG(st)) } else { format!("exit {}", libc::WEXITSTATUS(st)) });
}
/// Attend la fin des threads passagers : seul celui-ci et le premier du processus, qui dort, doivent rester.
fn alone() {
    let names = || -> Vec<String> { std::fs::read_dir("/proc/self/task").into_iter().flatten().flatten().filter_map(|t| std::fs::read_to_string(t.path().join("comm")).ok()).map(|n| n.trim().to_owned()).collect() };
    let end = Instant::now() + Duration::from_secs(1);
    while names().len() > 2 { if Instant::now() > end { eprintln!("[base] threads en trop au moment du fork : {:?}", names()); return; } std::thread::sleep(Duration::from_millis(1)); }
}

enum Next { /// `fresh` : la base a changé, il faut la préparer de nouveau.
    Fork { fresh: bool }, Retire }
fn args_of(fields: &[Vec<u8>]) -> Vec<String> { let n: usize = String::from_utf8_lossy(&fields[3]).parse().unwrap_or(0); fields[4..].iter().take(n).map(|a| String::from_utf8_lossy(a).into_owned()).collect() }

/// Met la base en état de servir cette demande.
fn request(world: &mut Option<World>, fields: &[Vec<u8>]) -> anyhow::Result<Next> {
    let project = PathBuf::from(std::ffi::OsString::from_vec(fields[2].clone()));
    let env = env_of(fields);
    // Les options portent un chemin relatif au client, mais la base n'en lit que le nom du binaire.
    let args = args_of(fields);
    let bin = args.iter().take_while(|a| *a != "--").skip_while(|a| *a != "--bin").nth(1).map(String::as_str);
    let Some(w) = world else { *world = Some(World::load(&project, bin, &env)?); return Ok(Next::Fork { fresh: true }) };
    if w.project != project { return Ok(Next::Fork { fresh: false }); }
    if w.included_changed() { return Ok(Next::Retire); }
    let shape = w.look(None, &env);
    let fresh = if shape.cargo != w.shape.cargo || shape.env != w.shape.env {
        set_env(&env);
        w.open(&project, bin, &shape, false)?;
        w.shape = w.look(None, &env);
        true
    } else {
        let any = w.update(&shape, false);
        w.shape = shape;
        any
    };
    // La session chargera ses bibliothèques C elle-même.
    unsafe { (*w.vm).set_libs(None); }
    Ok(Next::Fork { fresh })
}
fn set_env(env: &[(std::ffi::OsString, std::ffi::OsString)]) {
    // Aucun autre thread ne tourne.
    for (k, _) in std::env::vars_os() { unsafe { std::env::remove_var(k); } }
    for (k, v) in env { unsafe { std::env::set_var(k, v); } }
}

/// Le processus du programme.
fn session(w: &mut World, fields: &[Vec<u8>], fds: Vec<OwnedFd>, client: UnixStream) -> anyhow::Result<i32> {
    let start = Instant::now();
    let env = env_of(fields);
    set_env(&env);
    unsafe {
        libc::setsid();
        for (i, f) in fds.iter().enumerate() { libc::dup2(f.as_raw_fd(), i as i32); }
    }
    drop(fds);
    let args = args_of(fields);
    let cwd = PathBuf::from(std::ffi::OsString::from_vec(fields[4 + args.len()].clone()));
    std::env::set_current_dir(&cwd).with_context(|| cwd.display().to_string())?;
    say(&client, &format!("pid {}", std::process::id()));
    let c = client.try_clone()?;
    // Un client disparu emporte son programme, comme un terminal que l'on ferme.
    std::thread::Builder::new().name("client".into()).spawn(move || {
        let _ = std::io::Read::read(&mut &c, &mut [0; 1]);
        unsafe { libc::kill(libc::getpid(), libc::SIGHUP); }
        std::thread::sleep(Duration::from_secs(2));
        unsafe { libc::_exit(129) }
    })?;
    let _ = CLIENT.set(client);

    let o = options(&args)?;
    let mut how = "";
    if w.project != o.project {
        let top = tree(&o.project).0;
        alias(Some((w.top.clone(), top.clone())));
        let shape = w.look(Some(&top), &env);
        // Un fichier inclus n'est lu qu'une fois sous un même nom : s'il diffère, ce projet doit garder les siens.
        if w.included_changed() { how = ", rechargé"; alias(None); w.open(&o.project, o.bin.as_deref(), &shape, false)?; }
        else if shape.cargo != w.shape.cargo || shape.env != w.shape.env { how = ", par changement de graphe"; w.open(&o.project, o.bin.as_deref(), &shape, true)?; }
        else { how = ", comme modification"; w.update(&shape, true); }
    }
    let db = w.db();
    let (main, krate, name) = hir::attach_db(db, || main_of(db, o.bin.as_deref()))?;
    if krate != w.krate { w.krate = krate; let kept = w.front().without(&HashSet::new()); w.switch(&kept); }
    let vm = unsafe { &mut *w.vm };
    vm.set_libs(Some(&o.project));
    if !how.is_empty() { crate::memory::trim(); }
    let _ = PROFILE.set(Profile { vm, path: w.profile_path() });
    // Pour un programme qui ne s'arrête pas de lui-même.
    std::thread::Builder::new().name("profil".into()).stack_size(1 << 30).spawn(|| for s in [5, 60] { std::thread::sleep(Duration::from_secs(s)); note_profile(); })?;
    if !o.quiet { eprintln!("[kaochbuan] projet prêt en {:.1?}{how}", start.elapsed()); }
    let argv = argv(name, &o)?;
    if o.watch { return crate::watch(&o, unsafe { &raw mut (*w.front).db }, unsafe { &mut (*w.front).vfs }, w.vm, main, &argv); }
    // Un `main` neuf, sans la pile de la base.
    struct P(*const Machine<'static>);
    unsafe impl Send for P {}
    let p = P(w.vm);
    let r = std::thread::Builder::new().name("main".into()).stack_size(1 << 30).spawn(move || { let p = p; unsafe { &*p.0 }.main(main, &argv).map_err(|e| format!("{e:?}")) })?.join();
    note_profile();
    match r { Ok(Ok(code)) => Ok(code), Ok(Err(e)) => bail!(e), Err(_) => Ok(1) }
}
