//! What two loaded projects do not see the same way in their crates, apart from the text of the workspace.
use std::collections::{HashMap, HashSet};

use base_db::{BuiltCrateData, Crate, Env, ExtraCrateData, SourceDatabase, all_crates};
use cfg::CfgOptions;
use ide_db::RootDatabase;

use crate::reload::depend::Delta;

/// What decides the meaning of a crate, besides its text: data, extra data, options, environment.
pub type Facts = (BuiltCrateData, ExtraCrateData, CfgOptions, Env);

pub fn facts(db: &RootDatabase) -> HashMap<Crate, Facts> {
    all_crates(db)
        .iter()
        .map(|k| (*k, (k.data(db).clone(), k.extra_data(db).clone(), k.cfg_options(db).clone(), k.env(db).clone())))
        .collect()
}

/// True if a dependency can see the difference between these environments. The output folder of its build script has another
/// name as soon as an option changes, even if nothing reads it.
fn env_matters(db: &RootDatabase, k: Crate, old: &Env, new: &Env) -> bool {
    if old == new {
        return false;
    }
    const OUT: &str = "OUT_DIR";
    let rest = |e: &Env| {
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

/// Compares with the crates of `before`. `touched`: those whose text changed. Returns the crates that are exactly the same,
/// and what changed for the others.
pub fn compare(db: &RootDatabase, before: &HashMap<Crate, Facts>, touched: &HashSet<Crate>) -> (HashSet<Crate>, Delta) {
    let after = facts(db);
    let mut kept = HashSet::new();
    let mut delta = Delta::default();
    let named = |k: &Crate| k.data(db).target_kind.is_proc_macro();
    // The dependencies come before the crates that use them.
    for k in all_crates(db).iter() {
        let (new, local) = (&after[k], k.data(db).origin.is_local());
        let Some(old) = before.get(k) else {
            delta.lost.insert(*k);
            continue;
        };
        let (mut a, mut b) = (old.0.clone(), new.0.clone());
        let (was, now) = (std::mem::take(&mut a.dependencies), std::mem::take(&mut b.dependencies));
        let env =
            old.1.version != new.1.version || if local { old.3 != new.3 } else { env_matters(db, *k, &old.3, &new.3) };
        // A procedural macro acts only through its results, which will be compared. The code of the workspace notes
        // what it uses of a dependency: `depend` judges it.
        let mut lost = !local && (env || touched.contains(k))
            || a != b
            || old.1.display_name != new.1.display_name
            || local && old.2 != new.2
            || !local && now.iter().any(|d| was.contains(d) && delta.lost.contains(&d.crate_id) && !named(&d.crate_id));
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
            if !was.iter().any(|w| w.name == d.name) || local && delta.lost.contains(&d.crate_id) && !named(&d.crate_id)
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
        if same && (!local || old.0 == new.0 && new.0.dependencies.iter().all(|d| kept.contains(&d.crate_id))) {
            kept.insert(*k);
        }
    }
    (kept, delta)
}
