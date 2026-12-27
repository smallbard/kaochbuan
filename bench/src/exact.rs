//! Runs each case of the corpus natively and through the VM (or through rust-analyzer's MIR, `--ra`),
//! then compares the traces.
use std::{
    collections::HashMap,
    panic::{AssertUnwindSafe, catch_unwind},
    path::Path,
    process::Command,
    time::Instant,
};

use anyhow::{Context, bail};
use hir::{Crate, DefWithBody};
use hir_def::DefWithBodyId;
use hir_ty::{
    InferBodyId,
    db::HirDatabase,
    mir::{MirEvalError, interpret_mir},
};

use kaochbuan::{Fault, Machine};

use crate::ra_bench::{Front, functions, load};

pub fn run(project: &Path, rest: &[String]) -> anyhow::Result<()> {
    let filter = rest.iter().find(|a| !a.starts_with("--")).map_or("", |s| s);
    let show_mir = rest.iter().any(|a| a == "--mir");
    let use_ra = rest.iter().any(|a| a == "--ra");
    let show_il = rest.iter().any(|a| a == "--il");
    let out = Command::new("cargo").args(["run", "-q"]).current_dir(project).output()?;
    if !out.status.success() {
        bail!("{}", String::from_utf8_lossy(&out.stderr));
    }
    let native = String::from_utf8(out.stdout)?;
    let native: Vec<(&str, &str)> =
        native.lines().map(|l| l.split_once(' ').context("line")).collect::<Result<_, _>>()?;

    let Front { db, .. } = load(project)?;
    let mut verdicts: HashMap<&str, usize> = HashMap::new();
    let mut compiled = 0;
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
        let krate = fns.values().next().context("no function")?.module(&db).krate(&db);
        let vm = Machine::new(&db, krate.into());
        // Each case also goes, several times, through a machine that optimizes right away.
        let eager = Machine::new(&db, krate.into()).eager();
        for (name, expected) in native.iter().filter(|(n, _)| n.contains(filter)) {
            let f = *fns.get(*name).with_context(|| format!("{name} not found"))?;
            let id = DefWithBodyId::try_from(DefWithBody::from(f)).ok().context("no body")?;
            let DefWithBodyId::FunctionId(fid) = id else { bail!("function expected") };
            let t = Instant::now();
            // Err = no result; the text keeps the deepest cause.
            let got = catch_unwind(AssertUnwindSafe(|| -> Result<String, String> {
                let words = |b: &[u8]| {
                    b.as_chunks().0.iter().map(|c| u64::from_le_bytes(*c).to_string()).collect::<Vec<_>>().join(" ")
                };
                if !use_ra {
                    let run = |vm: &Machine<'_>| match vm.run(fid) {
                        Ok(b) => Ok(words(&b)),
                        Err(Fault::Panic(m)) => Err(format!("Panic({m})")),
                        Err(Fault::Error(m)) => Err(m),
                        Err(Fault::Exit(c)) => Err(format!("exit {c}")),
                    };
                    let first = run(&vm);
                    // An error of the VM is already a failure: no need to insist.
                    if matches!(&first, Err(e) if !e.starts_with("Panic(")) {
                        return first;
                    }
                    for i in 0..6 {
                        let r = run(&eager);
                        if r != first {
                            return Ok(format!("{} (optimized, round {i})", r.unwrap_or_else(|e| e)));
                        }
                    }
                    return first;
                }
                let body = db.mir_body(InferBodyId::from(id)).map_err(|e| format!("MIR: {e:?}"))?;
                let (r, _) = interpret_mir(&db, body, false, None).map_err(|e| describe(&db, e))?;
                Ok(words(&r.map_err(|e| describe(&db, e))?.memory))
            }))
            .unwrap_or_else(|_| Err("internal panic".into()));
            let ms = t.elapsed().as_secs_f64() * 1e3;
            let trim = |s: &str| s.trim_end_matches(" 0").to_owned();
            let (verdict, detail) = match &got {
                Ok(v) if v == expected => ("identical", String::new()),
                Ok(v) => ("DIVERGENT", format!("\n      native: {}\n      got:    {}", trim(expected), trim(v))),
                Err(e)
                    if *expected == "panic" && if use_ra { e.contains("Panic") } else { e.starts_with("Panic(") } =>
                {
                    ("identical", " (panic)".into())
                }
                Err(e) => (
                    "failure",
                    format!(
                        "\n      {}",
                        e.split_whitespace().collect::<Vec<_>>().join(" ").chars().take(420).collect::<String>()
                    ),
                ),
            };
            *verdicts.entry(verdict).or_default() += 1;
            println!("  {verdict:<10} {name:<34} {ms:>8.1} ms{detail}");
            if show_il {
                println!("{}", vm.dump(fid));
            }
            compiled += vm.tiers.compiled() + eager.tiers.compiled();
            if show_mir {
                println!("{}", DefWithBody::from(f).debug_mir(&db));
            }
        }
        Ok(())
    })?;
    println!("summary: {verdicts:?}, {compiled} compiled functions");
    let bad: usize = verdicts.iter().filter(|(v, _)| **v != "identical").map(|(_, n)| n).sum();
    if bad != 0 {
        bail!("{bad} cases differ from native code");
    }
    if verdicts.is_empty() {
        bail!("no case is named like `{filter}`");
    }
    Ok(())
}

/// Deepest cause, with the function where it happened.
fn describe(db: &ide_db::RootDatabase, mut e: MirEvalError<'_>) -> String {
    let mut at = String::new();
    while let MirEvalError::InFunction(inner, stack) = e {
        if let Some(f) = stack.iter().find_map(|(f, ..)| f.as_ref().left()) {
            let f = hir::Function::from(*f);
            let krate = f.module(db).krate(db).display_name(db).map_or("?".into(), |n| n.to_string());
            at = format!(" in {krate}::{}", f.name(db).as_str());
        }
        e = *inner;
    }
    format!("{e:?}{at}")
}
