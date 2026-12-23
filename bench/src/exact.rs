//! Exécute chaque cas du corpus en natif et via le MIR de rust-analyzer, puis compare les traces.
use std::{collections::HashMap, panic::{AssertUnwindSafe, catch_unwind}, path::Path, process::Command, time::Instant};

use anyhow::{Context, bail};
use hir::{Crate, DefWithBody};
use hir_def::DefWithBodyId;
use hir_ty::{InferBodyId, db::HirDatabase, mir::{MirEvalError, interpret_mir}};

use crate::ra_bench::{functions, load};

pub fn run(project: &Path, rest: &[String]) -> anyhow::Result<()> {
    let filter = rest.iter().find(|a| !a.starts_with("--")).map_or("", |s| s);
    let show_mir = rest.iter().any(|a| a == "--mir");
    let out = Command::new("cargo").args(["run", "-q"]).current_dir(project).output()?;
    if !out.status.success() { bail!("{}", String::from_utf8_lossy(&out.stderr)); }
    let native = String::from_utf8(out.stdout)?;
    let native: Vec<(&str, &str)> = native.lines().map(|l| l.split_once(' ').context("ligne")).collect::<Result<_, _>>()?;

    let (db, _vfs, _pm) = load(project)?;
    let mut verdicts: HashMap<&str, usize> = HashMap::new();
    hir::attach_db(&db, || -> anyhow::Result<()> {
        let mut fns = HashMap::new();
        for krate in Crate::all(&db).into_iter().filter(|k| k.origin(&db).is_local()) {
            for m in krate.modules(&db) {
                let Some(module) = m.name(&db) else { continue };
                for f in functions(&db, m) {
                    fns.insert(format!("{}::{}", module.as_str(), f.name(&db).as_str()), f);
                }
            }
        }
        for (name, expected) in native.iter().filter(|(n, _)| n.contains(filter)) {
            let f = *fns.get(*name).with_context(|| format!("{name} introuvable"))?;
            let id = DefWithBodyId::try_from(DefWithBody::from(f)).ok().context("pas de corps")?;
            let t = Instant::now();
            // Err = pas de résultat ; le texte garde la cause la plus profonde.
            let got = catch_unwind(AssertUnwindSafe(|| -> Result<String, String> {
                let body = db.mir_body(InferBodyId::from(id)).map_err(|e| format!("MIR : {e:?}"))?;
                let (r, _) = interpret_mir(&db, body, false, None).map_err(|e| describe(&db, e))?;
                let a = r.map_err(|e| describe(&db, e))?;
                Ok(a.memory.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()).to_string())
                    .collect::<Vec<_>>().join(" "))
            })).unwrap_or_else(|_| Err("panique interne de rust-analyzer".into()));
            let ms = t.elapsed().as_secs_f64() * 1e3;
            let trim = |s: &str| s.trim_end_matches(" 0").to_owned();
            let (verdict, detail) = match &got {
                Ok(v) if v == expected => ("identique", String::new()),
                Ok(v) => ("DIVERGENT", format!("\n      natif : {}\n      MIR   : {}", trim(expected), trim(v))),
                Err(e) if *expected == "panic" && e.contains("Panic") => ("identique", " (panic)".into()),
                Err(e) => ("échec", format!("\n      {}", e.split_whitespace().collect::<Vec<_>>().join(" ").chars().take(260).collect::<String>())),
            };
            *verdicts.entry(verdict).or_default() += 1;
            println!("  {verdict:<10} {name:<34} {ms:>8.1} ms{detail}");
            if show_mir { println!("{}", DefWithBody::from(f).debug_mir(&db)); }
        }
        Ok(())
    })?;
    println!("bilan : {verdicts:?}");
    Ok(())
}

/// Cause la plus profonde, avec la fonction où elle s'est produite.
fn describe(db: &ide_db::RootDatabase, mut e: MirEvalError<'_>) -> String {
    let mut at = String::new();
    while let MirEvalError::InFunction(inner, stack) = e {
        if let Some(f) = stack.iter().find_map(|(f, ..)| f.as_ref().left()) {
            let f = hir::Function::from(*f);
            let krate = f.module(db).krate(db).display_name(db).map_or("?".into(), |n| n.to_string());
            at = format!(" dans {krate}::{}", f.name(db).as_str());
        }
        e = *inner;
    }
    format!("{e:?}{at}")
}
