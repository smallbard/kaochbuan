//! Speed of the interpreter, compared with native debug and release on `conformance/src/speed.rs`.
use std::{
    collections::HashMap,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

use anyhow::{Context, bail};
use hir::Crate;
use hir_def::DefWithBodyId;
use kaochbuan::Machine;

use crate::ra_bench::{Front, functions, load};

fn native(project: &Path, profile: &str) -> anyhow::Result<Vec<(String, u64, f64)>> {
    let out =
        Command::new("cargo").args(["run", "-q", "--profile", profile, "--", "speed"]).current_dir(project).output()?;
    if !out.status.success() {
        bail!("{}", String::from_utf8_lossy(&out.stderr));
    }
    String::from_utf8(out.stdout)?
        .lines()
        .map(|l| {
            let mut w = l.split(' ');
            let mut next = || w.next().context("line");
            Ok((next()?.to_owned(), next()?.parse()?, next()?.parse()?))
        })
        .collect()
}

fn cpu() -> Duration {
    let mut t: libc::timespec = unsafe { std::mem::zeroed() };
    assert_eq!(unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut t) }, 0);
    Duration::new(t.tv_sec as u64, t.tv_nsec as u32)
}

pub fn run(project: &Path, rest: &[String]) -> anyhow::Result<()> {
    let filter = rest.iter().find(|a| !a.starts_with("--")).map_or("", |s| s);
    let show_il = rest.iter().any(|a| a == "--il");
    let (dev, release) = (native(project, "dev")?, native(project, "release")?);
    let Front { db, .. } = load(project)?;
    hir::attach_db(&db, || -> anyhow::Result<()> {
        let mut fns = HashMap::new();
        for krate in Crate::all(&db).into_iter().filter(|k| k.origin(&db).is_local()) {
            for m in krate.modules(&db).into_iter().filter(|m| m.name(&db).is_some_and(|n| n.as_str() == "speed")) {
                for f in functions(&db, m) {
                    fns.insert(f.name(&db).as_str().to_owned(), f);
                }
            }
        }
        println!("Minimum CPU time of a call. \"1st\": translation included; \"jit\": compiled functions.");
        println!(
            "{:<10} {:>9} {:>9} {:>10} {:>10} {:>7} {:>7} {:>9} {:>9}",
            "", "1st ms", "VM µs", "debug µs", "release µs", "jit", "opt ms", "× debug", "× release"
        );
        let mut logs = [0f64; 2];
        let mut n = 0;
        for ((name, want, d), (_, _, r)) in dev.iter().zip(&release).filter(|(a, _)| a.0.contains(filter)) {
            let f = *fns.get(name).with_context(|| format!("{name} not found"))?;
            let DefWithBodyId::FunctionId(id) =
                DefWithBodyId::try_from(hir::DefWithBody::from(f)).ok().context("no body")?
            else {
                bail!("function expected")
            };
            let vm = Machine::new(&db, f.module(&db).krate(&db).into());
            let t = cpu();
            let got = match vm.run(id) {
                Ok(b) => u64::from_le_bytes(b[..].try_into()?),
                Err(e) => {
                    println!("{name:<10} failure: {e:?}");
                    continue;
                }
            };
            let first = (cpu() - t).as_secs_f64() * 1e3;
            if got != *want {
                println!("{name:<10} DIVERGENT: {got}, native {want}");
                continue;
            }
            let (start, mut best) = (Instant::now(), f64::MAX);
            for i in 0.. {
                if i >= 5 && start.elapsed() > Duration::from_secs(2) {
                    break;
                }
                let t = cpu();
                let _ = vm.run(id);
                best = best.min((cpu() - t).as_secs_f64() * 1e9);
            }
            println!(
                "{name:<10} {first:>9.1} {:>9.1} {:>10.2} {:>10.2} {:>7} {:>7.1} {:>9.1} {:>9.0}",
                best / 1e3,
                d / 1e3,
                r / 1e3,
                vm.tiers.compiled(),
                vm.tiers.optimized().1.as_secs_f64() * 1e3,
                best / d,
                best / r
            );
            if show_il {
                let ops = vm.count(id).map_err(|e| anyhow::anyhow!("{e:?}"))?;
                println!("{ops} instructions\n{}", vm.dump(id));
            }
            logs[0] += (best / d).ln();
            logs[1] += (best / r).ln();
            n += 1;
        }
        let g = |x: f64| (x / n as f64).exp();
        println!("geometric mean: {:.1} × debug, {:.0} × release", g(logs[0]), g(logs[1]));
        Ok(())
    })
}
