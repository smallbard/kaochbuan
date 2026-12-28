//! Loading a Cargo project in rust-analyzer.
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    time::{Duration, Instant},
};

use base_db::{
    Crate, CrateGraphBuilder, CrateWorkspaceData, LibraryRoots, LocalRoots, ProcMacroLoadingError, ProcMacroPaths,
    SourceDatabase, SourceRoot, SourceRootId, TargetKind, all_crates, relevant_crates,
};
use hir_expand::proc_macro::ProcMacrosBuilder;
use ide_db::{ChangeWithProcMacros, RootDatabase};
use load_cargo::{ProjectFolders, SourceRootConfig};
use project_model::{
    CargoConfig, ProjectManifest, ProjectWorkspace, ProjectWorkspaceKind, RustLibSource, TargetDirectoryConfig,
};
use salsa::{Durability, Setter};
use triomphe::Arc;
use vfs::{
    AbsPath, AbsPathBuf,
    file_set::FileSet,
    loader::{Directories, Entry},
};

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

pub use crate::front::{
    cache::{Turn, cache, cargo_dir, cargo_env, exclusive},
    touchups::fix,
};
use crate::{
    front::{
        cache::{keep_outputs, set_local},
        compare::{Facts, compare, facts},
        macros::Server,
    },
    reload::depend::Delta,
};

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
        hir_expand::builtin::MODULE_PATH.get_or_init(|| crate::front::type_name::module_path);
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
/// Tells the common folder of cargo which packages are ours.
fn name_packages(ws: &ProjectWorkspace) {
    if let ProjectWorkspaceKind::Cargo { cargo, .. } = &ws.kind {
        let packages = cargo
            .packages()
            .map(|p| &cargo[p])
            .filter(|p| p.is_local)
            .map(|p| (p.name.clone(), PathBuf::from(p.manifest.parent().to_string())))
            .collect();
        set_local(PathBuf::from(ws.workspace_root().to_string()), packages);
    }
}
/// Builds and runs the build scripts, and builds the procedural macros.
fn run_scripts(ws: &mut ProjectWorkspace, config: &CargoConfig) -> anyhow::Result<()> {
    hir_expand::OUTPUTS.write().unwrap_or_else(|e| e.into_inner()).clear();
    // Only here: the other uses of the configuration would show this variable to the program.
    let extra_env = cargo_env().map(|(k, v)| (k.to_owned(), Some(v.to_owned()))).into_iter().collect();
    let scripts = ws.run_build_scripts(&CargoConfig { extra_env, ..config.clone() }, &|_| ())?;
    ws.set_build_scripts(scripts);
    Ok(())
}
fn load_macros(ws: &ProjectWorkspace, config: CargoConfig, macros: ProcMacroPaths) -> ProcMacrosBuilder {
    let server = match ws.find_sysroot_proc_macro_srv() {
        Some(Ok(p)) => {
            Ok(std::sync::Arc::new(Server { path: p, env: config.extra_env, version: ws.toolchain.clone() }))
        }
        Some(Err(e)) => Err(e.to_string()),
        None => Err("no macro server".into()),
    }
    .map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.into()));
    macros
        .into_iter()
        .map(|(k, p)| (k, p.and_then(|(_, p)| crate::front::macros::load(server.as_ref().map_err(Clone::clone)?, &p))))
        .collect()
}
impl Front {
    /// Loads this project in place of the previous one.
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
        name_packages(&ws);
        // Until the outputs are read and copied, no other worktree must write its own there.
        let turn = Turn::take()?;
        run_scripts(&mut ws, &config)?;
        turn.done();
        let built = lap();

        let folders = ProjectFolders::new(std::slice::from_ref(&ws), &[], None);
        self.describe(&ws, &folders);
        let dirs = self.list_folders(&folders);
        keep_outputs(&self.workspace, self.local.iter().filter(|d| d.starts_with(cargo_dir()) && d.is_dir()).cloned())?;
        let seen = self.read_folders(&dirs);
        drop(turn);
        self.forget_missing(&seen);
        let (graph, macros) = self.crate_graph(&ws, &config);
        let changed = self.vfs.take_changes();
        let edited: HashSet<vfs::FileId> = changed.keys().copied().collect();
        let reading = lap();

        self.set_roots(&under(folders.source_root_config));
        self.write_texts(changed);
        let macros = load_macros(&ws, config, macros);
        let before = facts(&self.db);
        self.set_graph(graph, macros, &before);
        self.touch_up();
        let touched = self.crates_of(&edited.into_iter().filter(|f| self.vfs.exists(*f)).collect::<Vec<_>>());
        (self.kept, self.delta) = compare(&self.db, &before, &touched);
        Ok([metadata, built, reading, lap()])
    }
    /// Its packages and the folders of its sources.
    fn describe(&mut self, ws: &ProjectWorkspace, folders: &ProjectFolders) {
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
    }
    /// Reads the isolated files, and returns the folders that remain to be read.
    fn list_folders<'a>(&mut self, folders: &'a ProjectFolders) -> Vec<(&'a Directories, AbsPathBuf)> {
        let local: HashSet<usize> = folders.watch.iter().copied().collect();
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
        dirs
    }
    /// Reads these folders, and returns the files that they contain.
    fn read_folders(&mut self, dirs: &[(&Directories, AbsPathBuf)]) -> HashSet<AbsPathBuf> {
        let mut seen = HashSet::new();
        for (p, text) in read(dirs) {
            let p = known_as(&p);
            seen.insert(p.clone());
            self.vfs.set_file_contents(p.into(), Some(text));
        }
        seen
    }
    /// Removes the files that this project does not have.
    fn forget_missing(&mut self, seen: &HashSet<AbsPathBuf>) {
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
    }
    /// The crates, and the libraries of their procedural macros.
    fn crate_graph(&mut self, ws: &ProjectWorkspace, config: &CargoConfig) -> (CrateGraphBuilder, ProcMacroPaths) {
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
        let without = crate::front::profile::without_assertions(ws.workspace_root().as_ref());
        let without: HashSet<vfs::FileId> = without
            .iter()
            .filter_map(|p| vfs.file_id(&AbsPathBuf::assert_utf8(logical(p)).into()))
            .map(|f| f.0)
            .collect();
        (settle(graph, ws, &without), macros)
    }
    /// Gives the texts of the modified files to the database.
    fn write_texts(&mut self, changed: impl IntoIterator<Item = (vfs::FileId, vfs::ChangedFile)>) {
        let texts = crate::front::texts::Loading::start();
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
                crate::runtime::startup::mark(file, &text);
                // `set_file_text` would copy the text elsewhere.
                db.set_file_text_with_durability(file, "", Durability::HIGH);
                db.file_text(file).set_text(db).with_durability(Durability::HIGH).to(texts.text(&text));
            } else {
                db.set_file_text_with_durability(file, &text, Durability::LOW);
            }
        }
    }
    /// `before`: the crates of the previous project.
    fn set_graph(&mut self, graph: CrateGraphBuilder, macros: ProcMacrosBuilder, before: &HashMap<Crate, Facts>) {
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
    }
    /// Corrects the sources that rust-analyzer would read wrongly.
    fn touch_up(&mut self) {
        let mut change = ChangeWithProcMacros::default();
        let mut any = false;
        let files: Vec<_> = self.vfs.iter().map(|f| f.0).filter(|f| self.vfs.exists(*f)).collect();
        for (file, t) in
            crate::front::names::each(&self.db, &files, |db, f| Some((*f, fix(db, *f, db.file_text(*f).text(db))?)))
        {
            change.change_file(file, Some(t));
            any = true;
        }
        if any {
            self.db.apply_change(change);
        }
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
    let mut sets: BTreeMap<u64, Vec<vfs::VfsPath>> = Default::default();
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
/// back to those that read them. Also gives each crate the options of its profile. `without`: roots of those that do not have
/// `debug_assertions`. The crate numbers do not change.
fn settle(g: CrateGraphBuilder, ws: &ProjectWorkspace, without: &HashSet<vfs::FileId>) -> CrateGraphBuilder {
    let moved = hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()).is_some();
    let data = Arc::new(CrateWorkspaceData { target: ws.target.clone(), toolchain: ws.toolchain.clone() });
    let mut new = CrateGraphBuilder::default();
    for i in g.iter() {
        let k = &g[i];
        let mut env = k.env.clone();
        for v in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] {
            if moved && let Some(p) = env.get(v) {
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
            crate::front::profile::options(k, without.contains(&k.basic.root_file_id)),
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
