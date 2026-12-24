//! Chargement d'un projet Cargo dans rust-analyzer, et retouches de ses sources.
use std::{collections::{HashMap, HashSet}, path::{Path, PathBuf}, sync::atomic::{AtomicUsize, Ordering::Relaxed}, time::{Duration, Instant}};

use base_db::{Crate, CrateGraphBuilder, CrateWorkspaceData, TargetKind, all_crates, LibraryRoots, LocalRoots, ProcMacroLoadingError, SourceDatabase, SourceRoot, SourceRootId, relevant_crates};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use load_cargo::{ProjectFolders, SourceRootConfig};
use project_model::{CargoConfig, ProjectManifest, ProjectWorkspace, ProjectWorkspaceKind, RustLibSource, TargetDirectoryConfig};
use salsa::{Durability, Setter};
use triomphe::Arc;
use crate::macros::Server;
use vfs::{AbsPath, AbsPathBuf, file_set::FileSet, loader::{Directories, Entry}};
use syntax::{AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, TextRange, ast::{self, HasAttrs}};

/// Ce que tous les projets partagent sur le disque : `KAO_CACHE`, ou `~/.cache/kaochbuan`.
pub fn cache() -> PathBuf {
    let var = |n: &str| std::env::var_os(n).filter(|v| !v.is_empty()).map(PathBuf::from);
    var("KAO_CACHE").or_else(|| Some(var("XDG_CACHE_HOME").or_else(|| Some(var("HOME")?.join(".cache")))?.join("kaochbuan"))).unwrap_or_else(|| std::env::temp_dir().join("kaochbuan"))
}
/// Scripts de construction et macros compilés pour nous. Commun à tous les projets : une dépendance n'y est compilée
/// qu'une fois, et y garde le même `OUT_DIR` d'un worktree à l'autre.
pub fn cargo_dir() -> PathBuf { cache().join("cargo") }

/// Analyse le worktree `to` comme une modification de `from`, dont les fichiers gardent leur nom.
pub fn alias(dirs: Option<(PathBuf, PathBuf)>) { *hir_expand::REAL.write().unwrap_or_else(|e| e.into_inner()) = dirs; }
pub use hir_expand::{digest, moved, real};
/// Le nom sous lequel la base connaît ce fichier : l'inverse de `real`.
pub fn logical(p: &Path) -> PathBuf {
    let r = hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner());
    r.as_ref().and_then(|(from, to)| moved(p, to, from)).unwrap_or_else(|| p.to_owned())
}
/// Fichiers inclus par le code (`include_str!`…), et l'empreinte de ce qui y a été lu.
pub fn all_included() -> Vec<(PathBuf, u64)> { hir_expand::INCLUDED.lock().unwrap_or_else(|e| e.into_inner()).iter().map(|(p, h)| (p.clone(), *h)).collect() }

/// Un projet chargé, que l'on peut remplacer par un autre : fichiers, racines et crates communs gardent leur identité,
/// donc tout ce qui en a été déduit. Sans thread une fois chargé, il supporte un `fork`.
pub struct Front {
    pub db: RootDatabase,
    pub vfs: vfs::Vfs,
    /// Dossiers de dépendances déjà lus : leur contenu ne change pas.
    read: HashSet<AbsPathBuf>,
    roots: HashMap<(bool, Vec<Vec<u8>>), (SourceRootId, SourceRoot)>,
    rooted: HashMap<vfs::FileId, SourceRootId>,
    /// Crates que le dernier projet voit exactement comme le précédent.
    pub kept: HashSet<Crate>,
    pub workspace: PathBuf,
    /// Paquets locaux, et s'ils ont un script de construction.
    pub packages: Vec<(PathBuf, bool)>,
    /// Dossiers des sources locales.
    pub local: Vec<PathBuf>,
}

/// Durées : `cargo metadata`, scripts de construction, lecture, graphe.
pub type Times = [Duration; 4];

/// Même périmètre que `cargo build` : ni tests, ni cibles annexes.
pub fn load(project: &Path) -> anyhow::Result<Front> { let mut f = Front::default(); f.open(project)?; Ok(f) }

impl Default for Front {
    fn default() -> Self {
        let mut db = RootDatabase::new(None);
        db.enable_proc_attr_macros();
        Front { db, vfs: Default::default(), read: Default::default(), roots: Default::default(), rooted: Default::default(), kept: Default::default(), workspace: Default::default(), packages: vec![], local: vec![] }
    }
}
impl Front {
    pub fn open(&mut self, project: &Path) -> anyhow::Result<Times> {
        let mut clock = Instant::now();
        let mut lap = || std::mem::replace(&mut clock, Instant::now()).elapsed();
        let config = CargoConfig { sysroot: Some(RustLibSource::Discover), all_targets: false, set_test: false, target_dir_config: TargetDirectoryConfig::Directory(cargo_dir().to_string_lossy().as_ref().into()), ..Default::default() };
        let root = AbsPathBuf::assert_utf8(std::env::current_dir()?.join(project));
        let mut ws = ProjectWorkspace::load(ProjectManifest::discover_single(&root)?, &config, &|_| ())?;
        let metadata = lap();
        let scripts = ws.run_build_scripts(&config, &|_| ())?;
        ws.set_build_scripts(scripts);
        let built = lap();

        let folders = ProjectFolders::new(std::slice::from_ref(&ws), &[], None);
        let local: HashSet<usize> = folders.watch.iter().copied().collect();
        self.workspace = PathBuf::from(ws.workspace_root().to_string());
        self.packages.clear();
        if let ProjectWorkspaceKind::Cargo { cargo, .. } = &ws.kind {
            for p in cargo.packages().map(|p| &cargo[p]).filter(|p| p.is_local) { self.packages.push((PathBuf::from(p.manifest.parent().to_string()), p.targets.iter().any(|t| matches!(cargo[*t].kind, TargetKind::BuildScript)))); }
        }
        self.local = folders.load.iter().enumerate().filter(|(i, _)| local.contains(i)).filter_map(|(_, e)| match e { Entry::Directories(d) => Some(&d.include), _ => None }).flatten().map(|p| PathBuf::from(p.to_string())).collect();
        let mut dirs = vec![];
        for (i, e) in folders.load.iter().enumerate() {
            match e {
                Entry::Files(f) => for p in f { self.vfs.set_file_contents(known_as(p).into(), std::fs::read(p).ok()); },
                Entry::Directories(d) => for p in &d.include { if local.contains(&i) || self.read.insert(p.clone()) { dirs.push((d, p.clone())); } },
            }
        }
        let mut seen = HashSet::new();
        for (p, text) in read(&dirs) { let p = known_as(&p); seen.insert(p.clone()); self.vfs.set_file_contents(p.into(), Some(text)); }
        // Vu comme une modification d'un autre worktree, celui-ci peut avoir des fichiers en moins.
        if let Some((from, _)) = &*hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()) {
            let gone: Vec<_> = self.vfs.iter().filter(|(f, p)| self.vfs.exists(*f) && p.as_path().is_some_and(|p| Path::new(p.as_str()).starts_with(from) && !seen.contains(p) && !real(p.as_ref()).exists())).map(|(_, p)| p.clone()).collect();
            for p in gone { self.vfs.set_file_contents(p, None); }
        }
        let vfs = &mut self.vfs;
        let (graph, macros) = ws.to_crate_graph(&mut |p: &AbsPath| {
            let path = vfs::VfsPath::from(known_as(p));
            if vfs.file_id(&path).is_none() { vfs.set_file_contents(path.clone(), std::fs::read(p).ok()); }
            vfs.file_id(&path).and_then(|(f, out)| (out == vfs::FileExcluded::No).then_some(f))
        }, &config.extra_env);
        let graph = rename(graph, &ws);
        let changed = self.vfs.take_changes();
        let edited: HashSet<vfs::FileId> = changed.keys().copied().collect();
        let reading = lap();

        self.set_roots(&under(folders.source_root_config));
        for (file, c) in changed {
            let text = match c.change { vfs::Change::Create(t, _) | vfs::Change::Modify(t, _) => match t { vfs::FileContents::Text { text, .. } => text, vfs::FileContents::Binary(_) => String::new() }, _ => String::new() };
            let db = &mut self.db;
            let library = db.source_root(db.file_source_root(file).source_root_id(db)).source_root(db).is_library;
            db.set_file_text_with_durability(file, &text, if library { Durability::HIGH } else { Durability::LOW });
        }
        let server = match ws.find_sysroot_proc_macro_srv() {
            Some(Ok(p)) => Ok(std::sync::Arc::new(Server { path: p, env: config.extra_env.clone(), version: ws.toolchain.clone() })),
            Some(Err(e)) => Err(e.to_string()),
            None => Err("pas de serveur de macros".into()),
        }.map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.into()));
        let macros = macros.into_iter().map(|(k, p)| (k, p.and_then(|(_, p)| crate::macros::load(server.as_ref().map_err(Clone::clone)?, &p)))).collect();
        let facts = |db: &RootDatabase| -> HashMap<Crate, _> { all_crates(db).iter().map(|k| (*k, (k.data(db).clone(), k.extra_data(db).clone(), k.cfg_options(db).clone(), k.env(db).clone()))).collect() };
        let before = facts(&self.db);
        let mut change = ChangeWithProcMacros::default();
        change.set_crate_graph(graph);
        change.set_proc_macros(macros);
        self.db.apply_change(change);
        // Une dépendance ne bouge pas quand un autre worktree change le graphe : sans cela, tout ce qui en est déduit
        // serait revérifié, donc recopié dans chaque session.
        for k in all_crates(&self.db).iter().copied() {
            if before.contains_key(&k) || k.data(&self.db).origin.is_local() { continue; }
            let db = &mut self.db;
            macro_rules! firm { ($($get:ident $set:ident),*) => { $(let v = k.$get(db).clone(); k.$set(db).with_durability(Durability::HIGH).to(v);)* } }
            firm!(data set_data, extra_data set_extra_data, workspace_data set_workspace_data, cfg_options set_cfg_options, env set_env);
        }

        let mut change = ChangeWithProcMacros::default();
        let mut any = false;
        for (file, _) in self.vfs.iter() {
            if !self.vfs.exists(file) { continue; }
            let text = self.db.file_text(file).text(&self.db);
            if let Some(t) = fix(&self.db, file, text) { change.change_file(file, Some(t)); any = true; }
        }
        if any { self.db.apply_change(change); }
        let after = facts(&self.db);
        self.kept.clear();
        let touched = self.crates_of(&edited.into_iter().filter(|f| self.vfs.exists(*f)).collect::<Vec<_>>());
        // Les dépendances viennent avant les crates qui les utilisent.
        for k in all_crates(&self.db).iter() {
            let new = &after[k];
            if !touched.contains(k) && before.get(k).is_some_and(|old| old.0 == new.0 && old.1 == new.1 && old.2 == new.2 && old.3 == new.3) && new.0.dependencies.iter().all(|d| self.kept.contains(&d.crate_id)) { self.kept.insert(*k); }
        }
        Ok([metadata, built, reading, lap()])
    }
    /// Refait les macros des crates de ces paquets : elles ont pu lire un fichier qui a changé. Même chose pour les crates
    /// qui demandent leur dossier, dont le nom n'est plus vrai.
    /// Rend ces crates.
    pub fn refresh_macros(&mut self, packages: &HashSet<PathBuf>, moved: bool) -> Vec<Crate> {
        let db = &self.db;
        let dir = |k: &Crate| k.env(db).get("CARGO_MANIFEST_DIR").map(PathBuf::from);
        let mut old: Vec<Crate> = all_crates(db).iter().copied().filter(|k| k.data(db).origin.is_local() && dir(k).is_some_and(|d| packages.contains(&d))).collect();
        if moved {
            for (f, _) in self.vfs.iter() {
                if !self.vfs.exists(f) || self.rooted.get(&f).is_none_or(|r| db.source_root(*r).source_root(db).is_library) || !db.file_text(f).text(db).contains("CARGO_MANIFEST_") { continue; }
                for k in relevant_crates(db, f).iter() { if !old.contains(k) { old.push(*k); } }
            }
        }
        for k in &old {
            let mut env = k.env(&self.db).clone();
            for v in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] { if let Some(p) = env.get(v) { env.set(v, real(p.as_ref()).to_string_lossy()); } }
            k.set_env(&mut self.db).with_durability(Durability::MEDIUM).to(env);
        }
        old
    }
    /// Crates qui contiennent un de ces fichiers.
    pub fn crates_of(&self, files: &[vfs::FileId]) -> HashSet<Crate> { files.iter().flat_map(|f| relevant_crates(&self.db, *f).iter().copied()).collect() }
    pub fn locals(&self) -> HashSet<Crate> { all_crates(&self.db).iter().copied().filter(|k| k.data(&self.db).origin.is_local()).collect() }
    /// Toutes les crates, sauf celles-ci et celles qui en dépendent.
    pub fn without(&self, touched: &HashSet<Crate>) -> HashSet<Crate> {
        let mut kept = HashSet::new();
        for k in all_crates(&self.db).iter() { if !touched.contains(k) && k.data(&self.db).dependencies.iter().all(|d| kept.contains(&d.crate_id)) { kept.insert(*k); } }
        kept
    }
    /// Range les fichiers par racine. Une racine inchangée garde son numéro et n'est pas réécrite.
    fn set_roots(&mut self, config: &SourceRootConfig) {
        let mut names: HashMap<usize, Vec<Vec<u8>>> = HashMap::new();
        for (path, id) in config.fsc.roots() { names.entry(id as usize).or_default().push(path.clone()); }
        let mut kinds = [vec![], vec![]];
        for (i, root) in config.partition(&self.vfs).into_iter().enumerate() {
            let Some(mut name) = names.remove(&i) else {
                // Fichiers hors de toute racine de ce projet : ceux d'un projet précédent gardent la leur.
                let mut rest = FileSet::default();
                for f in root.iter() { if !self.rooted.contains_key(&f) && let Some(p) = root.path_for_file(&f) { rest.insert(f, p.clone()); } }
                if rest.iter().next().is_some() { let n = self.roots.len(); self.set_root((false, vec![n.to_ne_bytes().to_vec()]), SourceRoot::new_local(rest)); }
                continue;
            };
            name.sort();
            let library = root.is_library;
            kinds[library as usize].push(self.set_root((library, name), root));
        }
        let [local, library] = kinds.map(|k| k.into_iter().collect());
        let db = &mut self.db;
        if *LocalRoots::get(db).roots(db) != local { LocalRoots::get(db).set_roots(db).to(local); }
        if *LibraryRoots::get(db).roots(db) != library { LibraryRoots::get(db).set_roots(db).to(library); }
    }
    fn set_root(&mut self, name: (bool, Vec<Vec<u8>>), root: SourceRoot) -> SourceRootId {
        let next = SourceRootId(self.roots.len() as u32);
        let old = self.roots.get(&name);
        let id = old.map_or(next, |o| o.0);
        if old.is_some_and(|o| o.1 == root) { return id; }
        let d = if root.is_library { Durability::HIGH } else { Durability::LOW };
        for f in root.iter() { if self.rooted.insert(f, id) != Some(id) { self.db.set_file_source_root_with_durability(f, id, d); } }
        self.db.set_source_root_with_durability(id, Arc::new(root.clone()), d);
        self.roots.insert(name, (id, root));
        id
    }
}

/// Le nom sous lequel ce fichier entre dans la base.
fn known_as(p: &AbsPath) -> AbsPathBuf { AbsPathBuf::assert_utf8(logical(p.as_ref())) }
/// Les racines, sous ce même nom.
fn under(c: SourceRootConfig) -> SourceRootConfig {
    if hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()).is_none() { return c; }
    let mut sets: std::collections::BTreeMap<u64, Vec<vfs::VfsPath>> = Default::default();
    for (p, i) in c.fsc.roots() {
        // Encodage de `VfsPath` : un octet de genre, puis le chemin.
        if let Some(p) = p.get(1..).and_then(|p| std::str::from_utf8(p).ok()) { sets.entry(i).or_default().push(known_as(&AbsPathBuf::assert(p.into())).into()); }
    }
    let mut b = vfs::file_set::FileSetConfig::builder();
    for i in 0..=sets.keys().last().copied().unwrap_or(0) { b.add_file_set(sets.remove(&i).unwrap_or_default()); }
    SourceRootConfig { fsc: b.build(), local_filesets: c.local_filesets }
}
/// Donne aux crates locales les dossiers sous lesquels la base les connaît déjà ; `refresh_macros` rendra les vrais à
/// celles qui les lisent. Les numéros de crates ne changent pas.
fn rename(g: CrateGraphBuilder, ws: &ProjectWorkspace) -> CrateGraphBuilder {
    if hir_expand::REAL.read().unwrap_or_else(|e| e.into_inner()).is_none() { return g; }
    let data = Arc::new(CrateWorkspaceData { target: ws.target.clone(), toolchain: ws.toolchain.clone() });
    let mut new = CrateGraphBuilder::default();
    for i in g.iter() {
        let k = &g[i];
        let mut env = k.env.clone();
        for v in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] { if let Some(p) = env.get(v) { env.set(v, logical(p.as_ref()).to_string_lossy()); } }
        let attrs = k.basic.crate_attrs.iter().map(|a| a.trim_start_matches("#![").trim_end_matches(']').to_owned()).collect();
        let id = new.add_crate_root(k.basic.root_file_id, k.basic.edition, k.extra.display_name.clone(), k.extra.version.clone(), k.cfg_options.clone(), k.extra.potential_cfg_options.clone(), env, k.basic.origin.clone(), attrs, k.basic.target_kind, Arc::new(known_as(&k.basic.proc_macro_cwd)), data.clone());
        assert_eq!(id, i);
    }
    for i in g.iter() { for d in &g[i].basic.dependencies { let _ = new.add_dep(i, d.clone()); } }
    new
}

/// Lit tous les fichiers de ces dossiers, à plusieurs threads.
fn read(dirs: &[(&Directories, AbsPathBuf)]) -> Vec<(AbsPathBuf, Vec<u8>)> {
    fn walk(d: &Directories, dir: &AbsPath, out: &mut Vec<(AbsPathBuf, Vec<u8>)>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let Ok(p) = AbsPathBuf::try_from(e.path().to_string_lossy().as_ref()) else { continue };
            let Ok(mut t) = e.file_type() else { continue };
            if t.is_symlink() { match std::fs::metadata(&p) { Ok(m) => t = m.file_type(), Err(_) => continue } }
            if t.is_dir() { if d.contains_dir(&p) && !e.file_type().is_ok_and(|t| t.is_symlink() && dir.starts_with(&p)) { walk(d, &p, out); } }
            else if d.contains_file(&p) && let Ok(b) = std::fs::read(&p) { out.push((p, b)); }
        }
    }
    let next = AtomicUsize::new(0);
    std::thread::scope(|s| {
        let all: Vec<_> = (0..dirs.len().min(8)).map(|_| s.spawn(|| {
            let mut out = vec![];
            while let Some((d, p)) = dirs.get(next.fetch_add(1, Relaxed)) { walk(d, p, &mut out); }
            out
        })).collect();
        let mut v: Vec<_> = all.into_iter().flat_map(|t| t.join().expect("lecture")).collect();
        v.sort_by(|a, b| a.0.cmp(&b.0));
        v
    })
}

/// Un `#[cfg]` devant un élément de `vec![…]` est mal rattaché par rust-analyzer : il ne porte que sur le début
/// de l'expression. On efface donc nous-mêmes les éléments inactifs, sans changer aucune position.
pub fn fix(db: &dyn SourceDatabase, file: vfs::FileId, text: &str) -> Option<String> {
    if !text.contains("#[cfg(") || !text.contains("vec![") { return None; }
    let krate = *relevant_crates(db, file).first()?;
    let tree = SourceFile::parse(text, Edition::CURRENT).tree();
    let mut cuts = vec![];
    for m in tree.syntax().descendants().filter_map(ast::MacroCall::cast) {
        if m.path().is_none_or(|p| p.syntax().text() != "vec") { continue; }
        let Some(t) = m.token_tree() else { continue };
        elements(t.syntax(), &|p| active(p, krate.cfg_options(db)), &mut cuts);
    }
    if cuts.is_empty() { return None; }
    let mut out = text.as_bytes().to_vec();
    for r in cuts { for b in &mut out[usize::from(r.start())..usize::from(r.end())] { if *b != b'\n' { *b = b' '; } } }
    String::from_utf8(out).ok()
}
fn active(attr: &str, options: &cfg::CfgOptions) -> bool {
    let f = SourceFile::parse(&format!("{attr} fn f() {{}}"), Edition::CURRENT).tree();
    let cfg = f.syntax().descendants().find_map(ast::Fn::cast).and_then(|f| f.attrs().next()).and_then(|a| match a.meta() { Some(ast::Meta::CfgMeta(m)) => m.cfg_predicate(), _ => None });
    cfg.is_none_or(|c| options.check(&cfg::CfgExpr::parse_from_ast(c)) != Some(false))
}
fn elements(t: &SyntaxNode, active: &dyn Fn(&str) -> bool, cuts: &mut Vec<TextRange>) {
    let kids: Vec<_> = t.children_with_tokens().filter(|k| !k.kind().is_trivia()).collect();
    let mut start = 1;
    while start < kids.len().saturating_sub(1) {
        let end = (start..kids.len() - 1).find(|i| kids[*i].kind() == SyntaxKind::COMMA).unwrap_or(kids.len() - 2);
        let mut i = start;
        while i < end && kids[i].kind() == SyntaxKind::POUND && let NodeOrToken::Node(a) = &kids[i + 1] {
            let text = a.text().to_string();
            if !text.starts_with("[cfg(") { break; }
            if active(&format!("#{text}")) { cuts.push(TextRange::new(kids[i].text_range().start(), a.text_range().end())); }
            else { cuts.push(TextRange::new(kids[start].text_range().start(), kids[end].text_range().end())); break; }
            i += 2;
        }
        start = end + 1;
    }
}
