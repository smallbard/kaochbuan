use std::{collections::BTreeMap, path::Path, time::Instant};

use anyhow::Context;
use hir::{AssocItem, Crate, DefWithBody, ModuleDef};
use hir_def::DefWithBodyId;
use hir_ty::{InferBodyId, db::HirDatabase};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use load_cargo::{LoadCargoConfig, ProcMacroServerChoice, load_workspace_at};
use project_model::{CargoConfig, RustLibSource};

use crate::{Clock, Kind, Restore, Scenario, summary};

pub fn run(project: &Path, scenarios: &[Scenario], rest: &[String]) -> anyhow::Result<()> {
    let iterations: usize = rest.first().filter(|a| !a.starts_with("--")).map_or(Ok(10), |a| a.parse())?;
    let with_deps = rest.iter().any(|a| a == "--deps");

    let t = Instant::now();
    let (mut db, vfs, _proc_macros) = load(project)?;
    println!("== rust-analyzer\n  chargement du projet        : {:.1?}", t.elapsed());

    let t = Instant::now();
    let all = lower_all(&db, false);
    println!("  premier MIR du workspace    : {:.1?} (1 thread)", t.elapsed());
    all.print("workspace");

    for s in scenarios {
        let path = project.join(&s.file);
        let file = Restore::new(path.clone())?;
        let vfs_path = vfs::VfsPath::from(vfs::AbsPathBuf::assert_utf8(path));
        let (file_id, _) = vfs.file_id(&vfs_path).context("fichier inconnu du VFS")?;
        let baseline = lower_all(&db, false).failures();
        let (mut one, mut whole) = (vec![], vec![]);
        for i in 0..=iterations {
            file.write(&s.edited(&file.original, i)?)?;
            let t = Clock::start();
            let text = std::fs::read_to_string(project.join(&s.file))?;
            let mut change = ChangeWithProcMacros::default();
            change.change_file(file_id, Some(text));
            db.apply_change(change);
            // Retrouver la fonction fait partie du coût : la VM doit le payer aussi.
            let mir = mir_of(&db, file_id, &s.function, s.kind)?;
            let first = t.stop();
            anyhow::ensure!(mir.contains(&format!("{}", 1000 + i * 10)), "MIR périmé pour {}", s.name);
            let after = lower_all(&db, false).failures();
            anyhow::ensure!(after == baseline, "échecs MIR : {baseline} -> {after}");
            if i > 0 { one.push(first); whole.push(t.stop()); }
        }
        println!("  {:<40}\n    MIR de la fonction  {}\n    + tout le workspace {}",
            s.name, summary(&one), summary(&whole));
        let mut change = ChangeWithProcMacros::default();
        change.change_file(file_id, Some(file.original.clone()));
        db.apply_change(change);
    }

    if with_deps {
        let t = Instant::now();
        let deps = lower_all(&db, true);
        println!("  MIR des dépendances et de std : {:.1?}", t.elapsed());
        deps.print("dépendances + std");
    }
    Ok(())
}

pub fn load(project: &Path) -> anyhow::Result<(RootDatabase, vfs::Vfs, Option<impl Sized>)> {
    // Même périmètre que `cargo build` : ni tests, ni cibles annexes.
    let config = CargoConfig {
        sysroot: Some(RustLibSource::Discover),
        all_targets: false,
        set_test: false,
        ..Default::default()
    };
    let load = LoadCargoConfig {
        load_out_dirs_from_check: true,
        with_proc_macro_server: ProcMacroServerChoice::Sysroot,
        prefill_caches: false,
        num_worker_threads: 1,
        proc_macro_processes: 1,
    };
    load_workspace_at(project, &config, &load, &|_| ())
}

/// Le texte du MIR sert à vérifier qu'on mesure bien la nouvelle version.
fn mir_of(db: &RootDatabase, file: vfs::FileId, name: &str, kind: Kind) -> anyhow::Result<String> {
    hir::attach_db(db, || {
        let mut found = None;
        for krate in Crate::all(db).into_iter().filter(|k| k.origin(db).is_local()) {
            for module in krate.modules(db) {
                if module.definition_source_file_id(db).original_file(db).file_id(db) != file { continue; }
                for f in functions(db, module) {
                    if f.name(db).as_str() == name { found.get_or_insert(f); }
                }
            }
        }
        let f = found.with_context(|| format!("fonction {name} introuvable ({})", kind == Kind::Item))?;
        let id = DefWithBodyId::try_from(DefWithBody::from(f)).ok().context("pas de corps")?;
        let body = db.mir_body(InferBodyId::from(id)).map_err(|e| anyhow::anyhow!("{e:?}"))?;
        let _ = body;
        Ok(DefWithBody::from(f).debug_mir(db))
    })
}

pub fn functions(db: &RootDatabase, module: hir::Module) -> Vec<hir::Function> {
    bodies(db, module).into_iter().filter_map(|b| match b { DefWithBody::Function(f) => Some(f), _ => None }).collect()
}

fn bodies(db: &RootDatabase, module: hir::Module) -> Vec<DefWithBody> {
    let mut out = vec![];
    let mut assoc = |item: AssocItem| match item {
        AssocItem::Function(f) if f.has_body(db) => out.push(DefWithBody::from(f)),
        AssocItem::Const(c) if c.has_body(db) => out.push(DefWithBody::from(c)),
        _ => {}
    };
    for imp in module.impl_defs(db) { imp.items(db).into_iter().for_each(&mut assoc); }
    let decls = module.declarations(db);
    for d in &decls {
        if let ModuleDef::Trait(t) = d { t.items(db).into_iter().for_each(&mut assoc); }
    }
    for d in decls {
        match d {
            ModuleDef::Function(f) if f.has_body(db) => out.push(f.into()),
            ModuleDef::Const(c) if c.has_body(db) => out.push(c.into()),
            ModuleDef::Static(s) => out.push(s.into()),
            _ => {}
        }
    }
    out
}

#[derive(Default)]
struct Report { ok: usize, closures: usize, by_crate: BTreeMap<String, (usize, usize)>, errors: BTreeMap<String, (usize, String)> }

impl Report {
    fn failures(&self) -> usize { self.errors.values().map(|e| e.0).sum() }
    fn fail(&mut self, db: &RootDatabase, def: DefWithBody, e: String) {
        // Regroupe par variante d'erreur, sans les détails.
        let kind = if e.contains("NotSupported") { e.chars().take(70).collect::<String>() }
            else { e.split(['{', '(', '\n']).next().unwrap_or("").trim().to_owned() };
        let name = def.name(db).map_or("_".into(), |n| n.as_str().to_owned());
        let at = format!("{}::{name}", def.module(db).krate(db).display_name(db).map_or("?".into(), |n| n.to_string()));
        self.errors.entry(kind).or_insert((0, at)).0 += 1;
    }
    fn print(&self, label: &str) {
        let total = self.ok + self.failures();
        println!("  {label} : {total} corps (dont {} closures), {} échecs ({:.2} %)",
            self.closures, self.failures(), 100.0 * self.failures() as f64 / total.max(1) as f64);
        for (kind, (n, example)) in &self.errors { println!("    {n:>5} × {kind}   ex. {example}"); }
        let mut worst: Vec<_> = self.by_crate.iter().filter(|(_, v)| v.1 > 0).collect();
        worst.sort_by_key(|(_, v)| std::cmp::Reverse(v.1));
        for (k, (n, bad)) in worst.into_iter().take(8) { println!("      {k:<24} {bad}/{n}"); }
    }
}

fn lower_all(db: &RootDatabase, deps: bool) -> Report {
    hir::attach_db(db, || {
        let mut r = Report::default();
        for krate in Crate::all(db).into_iter().filter(|k| k.origin(db).is_local() != deps) {
            let name = krate.display_name(db).map_or("?".into(), |n| n.to_string());
            for def in krate.modules(db).into_iter().flat_map(|m| bodies(db, m)) {
                let Ok(id) = DefWithBodyId::try_from(def) else { continue };
                let before = r.failures();
                let count = r.ok + before;
                match db.mir_body(InferBodyId::from(id)) {
                    Ok(body) => {
                        r.ok += 1;
                        // Les closures ont leur propre MIR, éventuellement imbriqué.
                        let mut todo = body.closures.clone();
                        while let Some(c) = todo.pop() {
                            r.closures += 1;
                            match db.mir_body_for_closure(c) {
                                Ok(b) => { r.ok += 1; todo.extend(b.closures.iter().copied()); }
                                Err(e) => r.fail(db, def, format!("closure: {e:?}")),
                            }
                        }
                    }
                    Err(e) => r.fail(db, def, format!("{e:?}")),
                }
                let bad = r.failures() - before;
                let n = r.ok + r.failures() - count;
                let c = r.by_crate.entry(name.clone()).or_default();
                c.0 += n; c.1 += bad;
            }
        }
        r
    })
}
