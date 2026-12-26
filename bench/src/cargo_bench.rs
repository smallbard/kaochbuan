use std::{path::Path, process::Command, time::Instant};

use anyhow::{Context, bail};

use crate::{Clock, Restore, Scenario, summary};

pub fn run(project: &Path, scenarios: &[Scenario], rest: &[String]) -> anyhow::Result<()> {
    let [iterations, target, cargo_args @ ..] = rest else { bail!("cargo <iterations> <target-dir> <args...>") };
    let iterations: usize = iterations.parse()?;
    let cargo = || -> anyhow::Result<()> {
        let out = Command::new("cargo")
            .args(cargo_args)
            .current_dir(project)
            .env("CARGO_TARGET_DIR", target)
            .output()
            .context("cargo")?;
        if !out.status.success() {
            bail!("{}", String::from_utf8_lossy(&out.stderr));
        }
        Ok(())
    };
    println!("== cargo {}", cargo_args.join(" "));
    let t = Instant::now();
    cargo()?;
    println!("  preparation (cold if target is empty) : {:.1?}", t.elapsed());
    let t = Instant::now();
    cargo()?;
    println!("  no change                             : {:.1?}", t.elapsed());
    for s in scenarios {
        let file = Restore::new(project.join(&s.file))?;
        // The first round, not counted, brings the incremental cache to the "being edited" state.
        let mut times = vec![];
        for i in 0..=iterations {
            file.write(&s.edited(&file.original, i)?)?;
            let t = Clock::start();
            cargo()?;
            if i > 0 {
                times.push(t.stop());
            }
        }
        println!("  {:<40} {}", s.name, summary(&times));
    }
    Ok(())
}
