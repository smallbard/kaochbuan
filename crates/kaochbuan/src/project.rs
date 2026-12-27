//! Loading a Cargo project in rust-analyzer, and touch-ups of its sources.
use crate::depend::Delta;
use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    time::{Duration, Instant},
};

use crate::macros::Server;
use base_db::{
    Crate, CrateGraphBuilder, CrateWorkspaceData, LibraryRoots, LocalRoots, ProcMacroLoadingError, SourceDatabase,
    SourceRoot, SourceRootId, TargetKind, all_crates, relevant_crates,
};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use load_cargo::{ProjectFolders, SourceRootConfig};
use project_model::{
    CargoConfig, ProjectManifest, ProjectWorkspace, ProjectWorkspaceKind, RustLibSource, TargetDirectoryConfig,
};
use salsa::{Durability, Setter};
use syntax::{
    AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, TextRange,
    ast::{self, HasAttrs},
};
use triomphe::Arc;
use vfs::{
    AbsPath, AbsPathBuf,
    file_set::FileSet,
    loader::{Directories, Entry},
};

/// What all projects share on the disk: `KAO_CACHE`, or `~/.cache/kaochbuan`.
pub fn cache() -> PathBuf {
    let var = |n: &str| std::env::var_os(n).filter(|v| !v.is_empty()).map(PathBuf::from);
    var("KAO_CACHE")
        .or_else(|| Some(var("XDG_CACHE_HOME").or_else(|| Some(var("HOME")?.join(".cache")))?.join("kaochbuan")))
        .unwrap_or_else(|| std::env::temp_dir().join("kaochbuan"))
}
/// Build scripts and macros compiled for us. Shared by all projects: a dependency is compiled there
/// only once, and keeps the same `OUT_DIR` from one worktree to another.
pub fn cargo_dir() -> PathBuf {
    cache().join("cargo")
}

/// Settings of every call of cargo in this folder: with others, it would build everything again beside. The symbols of the
/// build scripts and of the macros would take two thirds of the space.
pub fn cargo_env() -> Option<(&'static str, &'static str)> {
    const STRIP: &str = "CARGO_PROFILE_DEV_BUILD_OVERRIDE_STRIP";
    std::env::var_os(STRIP).is_none().then_some((STRIP, "true"))
}

fn users() -> std::io::Result<std::fs::File> {
    std::fs::create_dir_all(cache())?;
    std::fs::File::create(cache().join("use.lock"))
}
/// Keeps the content of the cache until the end of this process, and of those that it creates by `fork`.
fn hold() -> std::io::Result<()> {
    static HELD: std::sync::Mutex<Option<std::fs::File>> = std::sync::Mutex::new(None);
    let mut held = HELD.lock().unwrap_or_else(|e| e.into_inner());
    if held.is_none() {
        let f = users()?;
        f.lock_shared()?;
        *held = Some(f);
    }
    Ok(())
}
/// The cache for oneself, as long as the file is open. `None`: a program uses it.
pub fn exclusive() -> std::io::Result<Option<std::fs::File>> {
    let f = users()?;
    match f.try_lock() {
        Ok(()) => Ok(Some(f)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(None),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
    }
}

/// Exclusive use of the common folder of cargo, on behalf of a worktree.
///
/// Cargo gives the same place there to the packages of all the worktrees of a project, and only compares dates: files
/// older than the last build pass for already built, even if it was for another worktree. What was built from something
/// else is therefore first declared to be redone.
pub struct Turn {
    _lock: std::fs::File,
    workspace: String,
    packages: Vec<(PathBuf, String)>,
}
/// Root of the last project opened, name and folder of its local packages.
static LOCAL: std::sync::Mutex<(PathBuf, Vec<(String, PathBuf)>)> = std::sync::Mutex::new((PathBuf::new(), vec![]));
impl Turn {
    pub fn take() -> std::io::Result<Turn> {
        hold()?;
        let lock = std::fs::File::create(cache().join("scripts.lock"))?;
        lock.lock()?;
        let local = LOCAL.lock().unwrap_or_else(|e| e.into_inner());
        let packages = local
            .1
            .iter()
            .map(|(name, dir)| {
                (cargo_dir().join("debug/build").join(name), format!("{:016x}", package_digest(&real(dir))))
            })
            .collect();
        let t = Turn { _lock: lock, workspace: real(&local.0).display().to_string(), packages };
        drop(local);
        for (u, _) in t.foreign() {
            match std::fs::remove_dir_all(u.join("fingerprint")) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
                _ => {}
            }
        }
        Ok(t)
    }
    /// What is built of these packages without carrying our mark, and this mark. A script can read anything in the
    /// worktree; a compiled crate only depends on its package, and on others that cargo follows.
    fn foreign(&self) -> Vec<(PathBuf, &str)> {
        let units = self.packages.iter().flat_map(|(d, content)| {
            std::fs::read_dir(d).into_iter().flatten().flatten().map(move |e| (e.path(), content))
        });
        units
            .map(|(u, content)| {
                let script = u.join("run").exists();
                (u, if script { &*self.workspace } else { content })
            })
            .filter(|(u, mark)| !std::fs::read_to_string(u.join("kaochbuan")).is_ok_and(|m| m == *mark))
            .collect()
    }
    /// To be called once cargo is done: what it built since is ours.
    pub fn done(&self) {
        for (u, m) in self.foreign() {
            if u.join("fingerprint").exists() {
                let _ = std::fs::write(u.join("kaochbuan"), m);
            }
        }
    }
}
/// Digest of the files of a package, without those of the packages it contains.
fn package_digest(dir: &Path) -> u64 {
    fn walk(dir: &Path, top: &Path, all: &mut Vec<(PathBuf, u64)>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let p = e.path();
            if e.file_name().to_string_lossy().starts_with('.') || e.file_name() == "target" || p == cache() {
                continue;
            }
            if p.is_dir() {
                if !p.join("Cargo.toml").exists() {
                    walk(&p, top, all);
                }
            } else if let Ok(b) = std::fs::read(&p) {
                all.push((p.strip_prefix(top).expect("inside").to_owned(), digest(&b)));
            }
        }
    }
    let mut all = vec![];
    walk(dir, dir, &mut all);
    all.sort();
    digest(format!("{all:?}").as_bytes())
}
/// Copies the outputs of the build scripts of this worktree. Cargo gives the same folder to all the worktrees of a
/// project: without this, another one would replace the generated code of a running program.
fn keep_outputs(workspace: &Path, dirs: impl Iterator<Item = PathBuf>) -> std::io::Result<()> {
    fn files(dir: &Path, base: &Path, out: &mut HashSet<PathBuf>) -> std::io::Result<()> {
        for e in std::fs::read_dir(dir)? {
            let p = e?.path();
            if p.is_dir() {
                files(&p, base, out)?;
            } else if p.is_file() {
                out.insert(p.strip_prefix(base).expect("inside").to_owned());
            }
        }
        Ok(())
    }
    let mine = cache().join("out").join(format!("{:016x}", digest(workspace.as_os_str().as_encoded_bytes())));
    let mut all = vec![];
    for from in dirs {
        let to = mine.join(from.strip_prefix(cargo_dir()).expect("in the common folder"));
        std::fs::create_dir_all(&to)?;
        let (mut new, mut old) = (HashSet::new(), HashSet::new());
        files(&from, &from, &mut new)?;
        files(&to, &to, &mut old)?;
        for f in old.difference(&new) {
            std::fs::remove_file(to.join(f))?;
        }
        for f in &new {
            let (text, to) = (std::fs::read(from.join(f))?, to.join(f));
            if std::fs::read(&to).is_ok_and(|t| t == text) {
                continue;
            }
            std::fs::create_dir_all(to.parent().expect("inside"))?;
            // Written next to it, then renamed: a program of this worktree can be reading it.
            let part = to.with_extension(format!("{}.part", std::process::id()));
            std::fs::write(&part, text)?;
            std::fs::rename(&part, &to)?;
        }
        all.push((from, to));
    }
    *hir_expand::OUTPUTS.write().unwrap_or_else(|e| e.into_inner()) = all;
    Ok(())
}
/// Analyzes the worktree `to` as a modification of `from`, whose files keep their name.
pub fn alias(dirs: Option<(PathBuf, PathBuf)>) {
    *hir_expand::REAL.write().unwrap_or_else(|e| e.into_inner()) = dirs;
}
pub use hir_expand::{digest, logical, moved, real};
/// Packages that include, by `include_str!` or `include_bytes!`, a file that changed since it was read. It is then forgotten:
/// `Front::refresh_macros` will have it read again.
pub fn stale_included() -> HashSet<PathBuf> {
    let mut out = HashSet::new();
    hir_expand::INCLUDED.lock().unwrap_or_else(|e| e.into_inner()).retain(|p, (h, packages)| {
        let same = digest(&std::fs::read(real(p)).unwrap_or_default()) == *h;
        if !same {
            out.extend(packages.iter().cloned());
        }
        same
    });
    out
}

/// A loaded project, which can be replaced by another: shared files, roots and crates keep their identity,
/// and so does everything derived from them. Without threads once loaded, it supports a `fork`.
pub struct Front {
    pub db: RootDatabase,
    pub vfs: vfs::Vfs,
    /// Dependency folders already read: their content does not change.
    read: HashSet<AbsPathBuf>,
    roots: HashMap<(bool, Vec<Vec<u8>>), (SourceRootId, SourceRoot)>,
    rooted: HashMap<vfs::FileId, SourceRootId>,
    /// Crates that the last project sees exactly like the previous one.
    pub kept: HashSet<Crate>,
    /// What changed for the others, apart from the text of their sources.
    pub delta: Delta,
    pub workspace: PathBuf,
    /// Local packages, and whether they have a build script.
    pub packages: Vec<(PathBuf, bool)>,
    /// Folders of the local sources.
    pub local: Vec<PathBuf>,
}

/// Durations: `cargo metadata`, build scripts, reading, graph.
pub type Times = [Duration; 4];

/// Same scope as `cargo build`: neither tests nor side targets.
pub fn load(project: &Path) -> anyhow::Result<Front> {
    let mut f = Front::default();
    f.open(project)?;
    Ok(f)
}

impl Default for Front {
    fn default() -> Self {
        let mut db = RootDatabase::new(None);
        db.enable_proc_attr_macros();
        hir_expand::builtin::MODULE_PATH.get_or_init(|| crate::type_name::module_path);
        Front {
            db,
            vfs: Default::default(),
            read: Default::default(),
            roots: Default::default(),
            rooted: Default::default(),
            kept: Default::default(),
            delta: Default::default(),
            workspace: Default::default(),
            packages: vec![],
            local: vec![],
        }
    }
}
/// True if a dependency can see the difference between these environments. The output folder of its build script has another
/// name as soon as an option changes, even if nothing reads it.
fn env_matters(db: &RootDatabase, k: Crate, old: &base_db::Env, new: &base_db::Env) -> bool {
    if old == new {
        return false;
    }
    const OUT: &str = "OUT_DIR";
    let rest = |e: &base_db::Env| {
        let mut v: Vec<(String, String)> = e.clone().into();
        v.retain(|(k, _)| k != OUT);
        v.sort();
        v
    };
    if rest(old) != rest(new) {
        return true;
    }
    let main = k.root_file_id(db).file_id(db);
    let root = db.source_root(db.file_source_root(main).source_root_id(db)).source_root(db);
    // Not the build script itself, beside this folder.
    let Some(dir) = root.path_for_file(&main).and_then(|p| p.parent()) else { return true };
    root.iter()
        .filter(|f| {
            root.path_for_file(f).is_some_and(|p| {
                p.starts_with(&dir) && p.name_and_extension().is_some_and(|n| n.1 == Some("rs") && n.0 != "build")
            })
        })
        .any(|f| db.file_text(f).text(db).contains(OUT))
}
impl Front {
    pub fn open(&mut self, project: &Path) -> anyhow::Result<Times> {
        let mut clock = Instant::now();
        let mut lap = || std::mem::replace(&mut clock, Instant::now()).elapsed();
        let config = CargoConfig {
            sysroot: Some(RustLibSource::Discover),
            all_targets: false,
            set_test: false,
            target_dir_config: TargetDirectoryConfig::Directory(cargo_dir().to_string_lossy().as_ref().into()),
            ..Default::default()
        };
        let root = AbsPathBuf::assert_utf8(std::env::current_dir()?.join(project));
        let mut ws = ProjectWorkspace::load(ProjectManifest::discover_single(&root)?, &config, &|_| ())?;
        let metadata = lap();
        if let ProjectWorkspaceKind::Cargo { cargo, .. } = &ws.kind {
            let local = cargo
                .packages()
                .map(|p| &cargo[p])
                .filter(|p| p.is_local)
                .map(|p| (p.name.clone(), PathBuf::from(p.manifest.parent().to_string())))
                .collect();
            *LOCAL.lock().unwrap_or_else(|e| e.into_inner()) = (PathBuf::from(ws.workspace_root().to_string()), local);
        }
        // Until the outputs are read and copied, no other worktree must write its own there.
        let turn = Turn::take()?;
        hir_expand::OUTPUTS.write().unwrap_or_else(|e| e.into_inner()).clear();
        // Only here: the other uses of the configuration would show this variable to the program.
        let extra_env = cargo_env().map(|(k, v)| (k.to_owned(), Some(v.to_owned()))).into_iter().collect();
        let scripts = ws.run_build_scripts(&CargoConfig { extra_env, ..config.clone() }, &|_| ())?;
        ws.set_build_scripts(scripts);
        turn.done();
        let built = lap();

        let folders = ProjectFolders::new(std::slice::from_ref(&ws), &[], None);
        let local: HashSet<usize> = folders.watch.iter().copied().collect();
        self.workspace = PathBuf::from(ws.workspace_root().to_string());
        self.packages.clear();
        if let ProjectWorkspaceKind::Cargo { cargo, .. } = &ws.kind {
            for p in cargo.packages().map(|p| &cargo[p]).filter(|p| p.is_local) {
                self.packages.push((
                    PathBuf::from(p.manifest.parent().to_string()),
                    p.targets.iter().any(|t| matches!(cargo[*t].kind, TargetKind::BuildScript)),
                ));
            }
        }
        self.local = folders
            .load
            .iter()
            .enumerate()
            .filter(|(i, _)| local.contains(i))
            .filter_map(|(_, e)| match e {
                Entry::Directories(d) => Some(&d.include),
                _ => None,
            })
            .flatten()
            .map(|p| PathBuf::from(p.to_string()))
            .collect();
        let mut dirs = vec![];
        for (i, e) in folders.load.iter().enumerate() {
            match e {
                Entry::Files(f) => {
                    for p in f {
                        self.vfs.set_file_contents(known_as(p).into(), std::fs::read(p).ok());
                    }
                }
                Entry::Directories(d) => {
                    for p in &d.include {
                        if local.contains(&i) || self.read.insert(p.clone()) {
                            dirs.push((d, p.clone()));
                        }
                    }
                }
            }
        }
        keep_outputs(&self.workspace, self.local.iter().filter(|d| d.starts_with(cargo_dir()) && d.is_dir()).cloned())?;
        let mut seen = HashSet::new();
        for (p, text) in read(&dirs) {
            let p = known_as(&p);
            seen.insert(p.clone());
            self.vfs.set_file_contents(p.into(), Some(text));
        }
        drop(turn);
        // Seen as a modification of another worktree, this one can have fewer files.
        if let Some((from, _)) = &*hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()) {
            let gone: Vec<_> = self
                .vfs
                .iter()
                .filter(|(f, p)| {
                    self.vfs.exists(*f)
                        && p.as_path().is_some_and(|p| {
                            Path::new(p.as_str()).starts_with(from) && !seen.contains(p) && !real(p.as_ref()).exists()
                        })
                })
                .map(|(_, p)| p.clone())
                .collect();
            for p in gone {
                self.vfs.set_file_contents(p, None);
            }
        }
        let vfs = &mut self.vfs;
        let (graph, macros) = ws.to_crate_graph(
            &mut |p: &AbsPath| {
                let path = vfs::VfsPath::from(known_as(p));
                if vfs.file_id(&path).is_none() {
                    vfs.set_file_contents(path.clone(), std::fs::read(p).ok());
                }
                vfs.file_id(&path).and_then(|(f, out)| (out == vfs::FileExcluded::No).then_some(f))
            },
            &config.extra_env,
        );
        let graph = rename(graph, &ws);
        let changed = self.vfs.take_changes();
        let edited: HashSet<vfs::FileId> = changed.keys().copied().collect();
        let reading = lap();

        self.set_roots(&under(folders.source_root_config));
        let texts = crate::texts::Loading::start();
        for (file, c) in changed {
            let text = match c.change {
                vfs::Change::Create(t, _) | vfs::Change::Modify(t, _) => match t {
                    vfs::FileContents::Text { text, .. } => text,
                    vfs::FileContents::Binary(_) => String::new(),
                },
                _ => String::new(),
            };
            let db = &mut self.db;
            let library = db.source_root(db.file_source_root(file).source_root_id(db)).source_root(db).is_library;
            if library {
                crate::startup::mark(file, &text);
                // `set_file_text` would copy the text elsewhere.
                db.set_file_text_with_durability(file, "", Durability::HIGH);
                db.file_text(file).set_text(db).with_durability(Durability::HIGH).to(texts.text(&text));
            } else {
                db.set_file_text_with_durability(file, &text, Durability::LOW);
            }
        }
        drop(texts);
        let server = match ws.find_sysroot_proc_macro_srv() {
            Some(Ok(p)) => {
                Ok(std::sync::Arc::new(Server { path: p, env: config.extra_env, version: ws.toolchain.clone() }))
            }
            Some(Err(e)) => Err(e.to_string()),
            None => Err("no macro server".into()),
        }
        .map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.into()));
        let macros = macros
            .into_iter()
            .map(|(k, p)| (k, p.and_then(|(_, p)| crate::macros::load(server.as_ref().map_err(Clone::clone)?, &p))))
            .collect();
        let facts = |db: &RootDatabase| -> HashMap<Crate, _> {
            all_crates(db)
                .iter()
                .map(|k| {
                    (*k, (k.data(db).clone(), k.extra_data(db).clone(), k.cfg_options(db).clone(), k.env(db).clone()))
                })
                .collect()
        };
        let before = facts(&self.db);
        let mut change = ChangeWithProcMacros::default();
        change.set_crate_graph(graph);
        change.set_proc_macros(macros);
        self.db.apply_change(change);
        // A dependency does not move when another worktree changes the graph: otherwise, everything derived from it
        // would be verified again, hence copied in each session.
        for k in all_crates(&self.db).iter().copied() {
            if before.contains_key(&k) || k.data(&self.db).origin.is_local() {
                continue;
            }
            let db = &mut self.db;
            macro_rules! firm { ($($get:ident $set:ident),*) => { $(let v = k.$get(db).clone(); k.$set(db).with_durability(Durability::HIGH).to(v);)* } }
            firm!(data set_data, extra_data set_extra_data, workspace_data set_workspace_data, cfg_options set_cfg_options, env set_env);
        }

        let mut change = ChangeWithProcMacros::default();
        let mut any = false;
        let files: Vec<_> = self.vfs.iter().map(|f| f.0).filter(|f| self.vfs.exists(*f)).collect();
        for (file, t) in
            crate::names::each(&self.db, &files, |db, f| Some((*f, fix(db, *f, db.file_text(*f).text(db))?)))
        {
            change.change_file(file, Some(t));
            any = true;
        }
        if any {
            self.db.apply_change(change);
        }
        let after = facts(&self.db);
        self.kept.clear();
        let touched = self.crates_of(&edited.into_iter().filter(|f| self.vfs.exists(*f)).collect::<Vec<_>>());
        let mut delta = Delta::default();
        let named = |k: &Crate| k.data(&self.db).target_kind.is_proc_macro();
        // The dependencies come before the crates that use them.
        for k in all_crates(&self.db).iter() {
            let (new, local) = (&after[k], k.data(&self.db).origin.is_local());
            let Some(old) = before.get(k) else {
                delta.lost.insert(*k);
                continue;
            };
            let (mut a, mut b) = (old.0.clone(), new.0.clone());
            let (was, now) = (std::mem::take(&mut a.dependencies), std::mem::take(&mut b.dependencies));
            let env = old.1.version != new.1.version
                || if local { old.3 != new.3 } else { env_matters(&self.db, *k, &old.3, &new.3) };
            // A procedural macro acts only through its results, which will be compared. The code of the workspace notes
            // what it uses of a dependency: `depend` judges it.
            let mut lost = !local && (env || touched.contains(k))
                || a != b
                || old.1.display_name != new.1.display_name
                || local && old.2 != new.2
                || !local
                    && now.iter().any(|d| was.contains(d) && delta.lost.contains(&d.crate_id) && !named(&d.crate_id));
            // One name more or less only concerns the code that writes it. In the text of a dependency, which has not
            // changed and still compiles, none does: an optional dependency that nothing used.
            for d in &was {
                if now.contains(d) {
                    continue;
                }
                match now.iter().find(|n| n.name == d.name) {
                    Some(n) if named(&n.crate_id) => {
                        delta.env.insert(*k);
                    }
                    Some(_) if !local => lost = true,
                    _ => delta.names.push((*k, d.name.to_string())),
                }
            }
            for d in &now {
                if !was.iter().any(|w| w.name == d.name)
                    || local && delta.lost.contains(&d.crate_id) && !named(&d.crate_id)
                {
                    delta.names.push((*k, d.name.to_string()));
                }
            }
            // Its text is the same, but not what `cfg` keeps of it.
            if !lost && old.2 != new.2 {
                if named(k) {
                    lost = true;
                } else {
                    delta.options.push((*k, old.2.clone(), new.2.clone()));
                }
            }
            if env {
                delta.env.insert(*k);
            }
            if lost {
                delta.lost.insert(*k);
            }
            let same = !lost && !env && !touched.contains(k);
            if same && (!local || old.0 == new.0 && new.0.dependencies.iter().all(|d| self.kept.contains(&d.crate_id)))
            {
                self.kept.insert(*k);
            }
        }
        self.delta = delta;
        Ok([metadata, built, reading, lap()])
    }
    /// Redoes the macros of the crates of these packages: they may have read a file that changed. Same thing for the crates
    /// that ask for their folder, whose name is no longer true.
    /// Returns these crates.
    pub fn refresh_macros(&mut self, packages: &HashSet<PathBuf>, moved: bool) -> Vec<Crate> {
        let db = &self.db;
        let dir = |k: &Crate| k.env(db).get("CARGO_MANIFEST_DIR").map(PathBuf::from);
        let mut old: Vec<Crate> = all_crates(db)
            .iter()
            .copied()
            .filter(|k| k.data(db).origin.is_local() && dir(k).is_some_and(|d| packages.contains(&d)))
            .collect();
        if moved {
            for (f, _) in self.vfs.iter() {
                if !self.vfs.exists(f)
                    || self.rooted.get(&f).is_none_or(|r| db.source_root(*r).source_root(db).is_library)
                    || !db.file_text(f).text(db).contains("CARGO_MANIFEST_")
                {
                    continue;
                }
                for k in relevant_crates(db, f) {
                    if !old.contains(k) {
                        old.push(*k);
                    }
                }
            }
        }
        for k in &old {
            let mut env = k.env(&self.db).clone();
            for v in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] {
                if let Some(p) = env.get(v) {
                    env.set(v, real(p.as_ref()).to_string_lossy());
                }
            }
            k.set_env(&mut self.db).with_durability(Durability::MEDIUM).to(env);
        }
        old
    }
    /// A new file, in the same package as another one.
    pub fn adopt(&mut self, file: vfs::FileId, near: vfs::FileId) {
        if let Some(r) = self.rooted.get(&near).copied() {
            self.rooted.insert(file, r);
        }
    }
    /// Rust files of the workspace, generated code included.
    pub fn sources(&self) -> Vec<vfs::FileId> {
        let library: HashMap<SourceRootId, bool> = self.roots.values().map(|(id, r)| (*id, r.is_library)).collect();
        self.vfs
            .iter()
            .filter(|(f, p)| {
                self.vfs.exists(*f)
                    && p.name_and_extension().is_some_and(|n| n.1 == Some("rs"))
                    && self.rooted.get(f).is_some_and(|r| library.get(r) == Some(&false))
            })
            .map(|f| f.0)
            .collect()
    }
    /// Crates that contain one of these files.
    pub fn crates_of(&self, files: &[vfs::FileId]) -> HashSet<Crate> {
        files.iter().flat_map(|f| relevant_crates(&self.db, *f).iter().copied()).collect()
    }
    pub fn locals(&self) -> HashSet<Crate> {
        all_crates(&self.db).iter().copied().filter(|k| k.data(&self.db).origin.is_local()).collect()
    }
    /// All the crates, except these and those that depend on them.
    pub fn without(&self, touched: &HashSet<Crate>) -> HashSet<Crate> {
        let mut kept = HashSet::new();
        for k in all_crates(&self.db).iter() {
            if !touched.contains(k) && k.data(&self.db).dependencies.iter().all(|d| kept.contains(&d.crate_id)) {
                kept.insert(*k);
            }
        }
        kept
    }
    /// Sorts the files by root. An unchanged root keeps its number and is not rewritten.
    fn set_roots(&mut self, config: &SourceRootConfig) {
        let mut names: HashMap<usize, Vec<Vec<u8>>> = HashMap::new();
        for (path, id) in config.fsc.roots() {
            names.entry(id as usize).or_default().push(path);
        }
        let mut kinds = [vec![], vec![]];
        for (i, root) in config.partition(&self.vfs).into_iter().enumerate() {
            let Some(mut name) = names.remove(&i) else {
                // Files outside any root of this project: those of a previous project keep theirs.
                let mut rest = FileSet::default();
                for f in root.iter() {
                    if !self.rooted.contains_key(&f)
                        && let Some(p) = root.path_for_file(&f)
                    {
                        rest.insert(f, p.clone());
                    }
                }
                if rest.iter().next().is_some() {
                    let n = self.roots.len();
                    self.set_root((false, vec![n.to_ne_bytes().to_vec()]), SourceRoot::new_local(rest));
                }
                continue;
            };
            name.sort();
            let library = root.is_library;
            kinds[library as usize].push(self.set_root((library, name), root));
        }
        let [local, library] = kinds.map(|k| k.into_iter().collect());
        let db = &mut self.db;
        if *LocalRoots::get(db).roots(db) != local {
            LocalRoots::get(db).set_roots(db).to(local);
        }
        if *LibraryRoots::get(db).roots(db) != library {
            LibraryRoots::get(db).set_roots(db).to(library);
        }
    }
    fn set_root(&mut self, name: (bool, Vec<Vec<u8>>), root: SourceRoot) -> SourceRootId {
        let next = SourceRootId(self.roots.len() as u32);
        let old = self.roots.get(&name);
        let id = old.map_or(next, |o| o.0);
        if old.is_some_and(|o| o.1 == root) {
            return id;
        }
        let d = if root.is_library { Durability::HIGH } else { Durability::LOW };
        for f in root.iter() {
            if self.rooted.insert(f, id) != Some(id) {
                self.db.set_file_source_root_with_durability(f, id, d);
            }
        }
        self.db.set_source_root_with_durability(id, Arc::new(root.clone()), d);
        self.roots.insert(name, (id, root));
        id
    }
}

/// The name under which this file enters the database.
fn known_as(p: &AbsPath) -> AbsPathBuf {
    AbsPathBuf::assert_utf8(logical(p.as_ref()))
}
/// The roots, under this same name.
fn under(c: SourceRootConfig) -> SourceRootConfig {
    if hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()).is_none() {
        return c;
    }
    let mut sets: std::collections::BTreeMap<u64, Vec<vfs::VfsPath>> = Default::default();
    for (p, i) in c.fsc.roots() {
        // Encoding of `VfsPath`: a kind byte, then the path.
        if let Some(p) = p.get(1..).and_then(|p| std::str::from_utf8(p).ok()) {
            sets.entry(i).or_default().push(known_as(&AbsPathBuf::assert(p.into())).into());
        }
    }
    let mut b = vfs::file_set::FileSetConfig::builder();
    for i in 0..=sets.keys().last().copied().unwrap_or(0) {
        b.add_file_set(sets.remove(&i).unwrap_or_default());
    }
    SourceRootConfig { fsc: b.build(), local_filesets: c.local_filesets }
}
/// Gives the local crates the folders under which the base already knows them; `refresh_macros` will give the real ones
/// back to those that read them. The crate numbers do not change.
fn rename(g: CrateGraphBuilder, ws: &ProjectWorkspace) -> CrateGraphBuilder {
    if hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()).is_none() {
        return g;
    }
    let data = Arc::new(CrateWorkspaceData { target: ws.target.clone(), toolchain: ws.toolchain.clone() });
    let mut new = CrateGraphBuilder::default();
    for i in g.iter() {
        let k = &g[i];
        let mut env = k.env.clone();
        for v in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] {
            if let Some(p) = env.get(v) {
                env.set(v, logical(p.as_ref()).to_string_lossy());
            }
        }
        let attrs =
            k.basic.crate_attrs.iter().map(|a| a.trim_start_matches("#![").trim_end_matches(']').to_owned()).collect();
        let id = new.add_crate_root(
            k.basic.root_file_id,
            k.basic.edition,
            k.extra.display_name.clone(),
            k.extra.version.clone(),
            k.cfg_options.clone(),
            k.extra.potential_cfg_options.clone(),
            env,
            k.basic.origin.clone(),
            attrs,
            k.basic.target_kind,
            Arc::new(known_as(&k.basic.proc_macro_cwd)),
            data.clone(),
        );
        assert_eq!(id, i);
    }
    for i in g.iter() {
        for d in &g[i].basic.dependencies {
            let _ = new.add_dep(i, d.clone());
        }
    }
    new
}

/// Reads all the files of these folders, with several threads.
fn read(dirs: &[(&Directories, AbsPathBuf)]) -> Vec<(AbsPathBuf, Vec<u8>)> {
    fn walk(d: &Directories, dir: &AbsPath, out: &mut Vec<(AbsPathBuf, Vec<u8>)>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let Ok(p) = AbsPathBuf::try_from(e.path().to_string_lossy().as_ref()) else { continue };
            let Ok(mut t) = e.file_type() else { continue };
            if t.is_symlink() {
                match std::fs::metadata(&p) {
                    Ok(m) => t = m.file_type(),
                    Err(_) => continue,
                }
            }
            if t.is_dir() {
                if d.contains_dir(&p) && !e.file_type().is_ok_and(|t| t.is_symlink() && dir.starts_with(&p)) {
                    walk(d, &p, out);
                }
            } else if d.contains_file(&p)
                && let Ok(b) = std::fs::read(&p)
            {
                out.push((p, b));
            }
        }
    }
    let next = AtomicUsize::new(0);
    std::thread::scope(|s| {
        let all: Vec<_> = (0..dirs.len().min(8))
            .map(|_| {
                s.spawn(|| {
                    let mut out = vec![];
                    while let Some((d, p)) = dirs.get(next.fetch_add(1, Relaxed)) {
                        walk(d, p, &mut out);
                    }
                    out
                })
            })
            .collect();
        let mut v: Vec<_> = all.into_iter().flat_map(|t| t.join().expect("reading")).collect();
        v.sort_by(|a, b| a.0.cmp(&b.0));
        v
    })
}

/// A `#[cfg]` before an element of `vec![…]` is badly attached by rust-analyzer: it only applies to the beginning
/// of the expression. We therefore erase the inactive elements ourselves, without changing any position.
pub fn fix(db: &dyn SourceDatabase, file: vfs::FileId, text: &str) -> Option<String> {
    if !text.contains("#[cfg(") || !text.contains("vec![") {
        return None;
    }
    let krate = *relevant_crates(db, file).first()?;
    let tree = SourceFile::parse(text, Edition::CURRENT).tree();
    let mut cuts = vec![];
    // By the tokens: a `vec!` inside another macro is not a call in the tree.
    for t in tree.syntax().descendants().filter_map(ast::TokenTree::cast) {
        let mut before = std::iter::successors(t.syntax().first_token(), |t| t.prev_token())
            .skip(1)
            .filter(|t| !t.kind().is_trivia());
        if before.next().is_none_or(|t| t.kind() != SyntaxKind::BANG) || before.next().is_none_or(|t| t.text() != "vec")
        {
            continue;
        }
        elements(t.syntax(), &|p| active(p, krate.cfg_options(db)), &mut cuts);
    }
    if cuts.is_empty() {
        return None;
    }
    let mut out = text.as_bytes().to_vec();
    for r in cuts {
        for b in &mut out[usize::from(r.start())..usize::from(r.end())] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    }
    String::from_utf8(out).ok()
}
fn active(attr: &str, options: &cfg::CfgOptions) -> bool {
    let f = SourceFile::parse(&format!("{attr} fn f() {{}}"), Edition::CURRENT).tree();
    let cfg =
        f.syntax().descendants().find_map(ast::Fn::cast).and_then(|f| f.attrs().next()).and_then(|a| match a.meta() {
            Some(ast::Meta::CfgMeta(m)) => m.cfg_predicate(),
            _ => None,
        });
    cfg.is_none_or(|c| options.check(&cfg::CfgExpr::parse_from_ast(c)) != Some(false))
}
fn elements(t: &SyntaxNode, active: &dyn Fn(&str) -> bool, cuts: &mut Vec<TextRange>) {
    let kids: Vec<_> = t.children_with_tokens().filter(|k| !k.kind().is_trivia()).collect();
    let mut start = 1;
    while start < kids.len().saturating_sub(1) {
        let end = (start..kids.len() - 1).find(|i| kids[*i].kind() == SyntaxKind::COMMA).unwrap_or(kids.len() - 2);
        let mut i = start;
        while i < end
            && kids[i].kind() == SyntaxKind::POUND
            && let NodeOrToken::Node(a) = &kids[i + 1]
        {
            let text = a.text().to_string();
            if !text.starts_with("[cfg(") {
                break;
            }
            if active(&format!("#{text}")) {
                cuts.push(TextRange::new(kids[i].text_range().start(), a.text_range().end()));
            } else {
                cuts.push(TextRange::new(kids[start].text_range().start(), kids[end].text_range().end()));
                break;
            }
            i += 2;
        }
        start = end + 1;
    }
}
