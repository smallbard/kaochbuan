//! What the development profile of cargo decides in the meaning of the code: `cfg(debug_assertions)`.
use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use base_db::{CrateBuilder, CrateOrigin};
use cfg::{CfgAtom, CfgDiff, CfgOptions};
use intern::sym;

/// Does something around this project speak of the setting? Almost none does: asking cargo is then useless.
fn mentioned(project: &Path) -> bool {
    let setting = |t: &str| t.contains("debug-assertions") || t.contains("debug_assertions");
    let variable = |n: &str| n.starts_with("CARGO_PROFILE_") && n.ends_with("_DEBUG_ASSERTIONS");
    let home = std::env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join(".cargo")));
    std::env::vars_os().any(|(n, _)| n.to_str().is_some_and(variable))
        || project
            .ancestors()
            .map(|d| d.join(".cargo"))
            .chain(home)
            .flat_map(|d| [d.join("config.toml"), d.join("config")])
            .chain(project.ancestors().map(|d| d.join("Cargo.toml")))
            .any(|f| std::fs::read_to_string(f).is_ok_and(|t| setting(&t)))
}

/// Root files of the crates that cargo would compile without `debug_assertions`.
pub fn without_assertions(project: &Path) -> HashSet<PathBuf> {
    if !mentioned(project) {
        return HashSet::new();
    }
    units(project).unwrap_or_else(|e| {
        eprintln!(
            "[kaochbuan] `debug_assertions` is on everywhere: cargo does not give the profile of each crate: {e}"
        );
        HashSet::new()
    })
}
fn units(project: &Path) -> Result<HashSet<PathBuf>, String> {
    let out = Command::new(std::env::var_os("CARGO").unwrap_or("cargo".into()))
        .args(["build", "--workspace", "--all-targets", "--offline", "--unit-graph", "-Zunstable-options"])
        .current_dir(project)
        // The graph is reserved to nightly versions. Nothing is compiled here.
        .env("RUSTC_BOOTSTRAP", "1")
        .stdin(Stdio::null())
        .output()
        .map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).trim().to_owned());
    }
    let graph: serde_json::Value = serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
    let mut on: HashMap<PathBuf, bool> = HashMap::new();
    for u in graph["units"].as_array().ok_or("no units")? {
        let (Some(file), Some(set)) = (u["target"]["src_path"].as_str(), u["profile"]["debug_assertions"].as_bool())
        else {
            return Err("unknown format".into());
        };
        // The same crate can also be there for a build script, with another profile.
        *on.entry(file.into()).or_default() |= set;
    }
    Ok(on.into_iter().filter(|u| !u.1).map(|u| u.0).collect())
}

/// The options of this crate. rust-analyzer leaves `debug_assertions` out, except in the standard library, which is
/// delivered compiled without it.
pub fn options(k: &CrateBuilder, without: bool) -> CfgOptions {
    let mut o = k.cfg_options.clone();
    if without || matches!(k.basic.origin, CrateOrigin::Lang(_)) {
        o.apply_diff(CfgDiff::new(vec![], vec![CfgAtom::Flag(sym::debug_assertions)]));
    } else {
        o.insert_atom(sym::debug_assertions);
    }
    o
}
