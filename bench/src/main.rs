//! Measures the "file modified -> MIR up to date" time through rust-analyzer, and
//! compares it with incremental cargo check / build on the same modifications.
//! The modified files are always restored: to be used on a copy.
mod cargo_bench;
mod exact;
mod ra_bench;
mod scan;
mod speed;
mod types;

use std::{
    path::{Path, PathBuf},
    time::Duration,
};

use anyhow::{Context, bail};
use serde::Deserialize;

#[derive(Deserialize)]
pub struct Scenario {
    pub name: String,
    pub file: PathBuf,
    /// Function whose new MIR is expected.
    pub function: String,
    pub anchor: String,
    pub kind: Kind,
}

#[derive(Deserialize, Clone, Copy, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Body,
    Item,
}

impl Scenario {
    /// Text of iteration `i`: one more line each time, like a real edit.
    pub fn edited(&self, original: &str, i: usize) -> anyhow::Result<String> {
        if original.matches(&self.anchor).count() != 1 {
            bail!("missing or ambiguous anchor for `{}`", self.name);
        }
        let stmt: String = (0..=i)
            .map(|k| {
                format!(
                    "let b{k} = std::hint::black_box({}u64); if b{k} == 0 {{ eprintln!(\"bench {{b{k}}}\"); }}\n",
                    1000 + i * 10 + k
                )
            })
            .collect();
        let new = match self.kind {
            Kind::Body => stmt,
            Kind::Item => format!("/// Bench.\npub fn bench_added(&self) {{\n{stmt}}}\n"),
        };
        Ok(original.replacen(&self.anchor, &format!("{}{new}", self.anchor), 1))
    }
}

/// Restores the file even in case of error.
pub struct Restore {
    path: PathBuf,
    pub original: String,
}
impl Restore {
    pub fn new(path: PathBuf) -> anyhow::Result<Self> {
        let original = std::fs::read_to_string(&path).with_context(|| path.display().to_string())?;
        Ok(Self { path, original })
    }
    pub fn write(&self, text: &str) -> anyhow::Result<()> {
        Ok(std::fs::write(&self.path, text)?)
    }
}
impl Drop for Restore {
    fn drop(&mut self) {
        let _ = std::fs::write(&self.path, &self.original);
    }
}

/// Real time and CPU time (this process + finished children), less sensitive to the load.
#[derive(Clone, Copy)]
pub struct Clock {
    wall: std::time::Instant,
    cpu: Duration,
}
#[derive(Clone, Copy)]
pub struct Sample {
    pub wall: Duration,
    pub cpu: Duration,
}
impl Clock {
    pub fn start() -> Self {
        Self { wall: std::time::Instant::now(), cpu: cpu_time() }
    }
    pub fn stop(&self) -> Sample {
        Sample { wall: self.wall.elapsed(), cpu: cpu_time() - self.cpu }
    }
}
fn cpu_time() -> Duration {
    [libc::RUSAGE_SELF, libc::RUSAGE_CHILDREN]
        .into_iter()
        .map(|who| {
            let mut u: libc::rusage = unsafe { std::mem::zeroed() };
            assert_eq!(unsafe { libc::getrusage(who, &mut u) }, 0);
            [u.ru_utime, u.ru_stime]
                .iter()
                .map(|t| Duration::new(t.tv_sec as u64, t.tv_usec as u32 * 1000))
                .sum::<Duration>()
        })
        .sum()
}

pub fn summary(samples: &[Sample]) -> String {
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    let sorted = |f: fn(&Sample) -> Duration| {
        let mut v: Vec<_> = samples.iter().map(f).collect();
        v.sort();
        v
    };
    let (w, c) = (sorted(|s| s.wall), sorted(|s| s.cpu));
    format!(
        "real median {:>7.1} ms (min {:.1}, max {:.1})   CPU median {:>7.1} ms",
        ms(w[w.len() / 2]),
        ms(w[0]),
        ms(w[w.len() - 1]),
        ms(c[c.len() / 2])
    )
}

fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if let [_, cmd, project] = &args[..]
        && cmd == "scan"
    {
        return scan::run(&std::fs::canonicalize(project)?);
    }
    if let [_, cmd, project, rest @ ..] = &args[..]
        && cmd == "types"
    {
        return types::run(&std::fs::canonicalize(project)?, rest.first().map_or("", |s| s));
    }
    if let [_, cmd, project, rest @ ..] = &args[..]
        && (cmd == "exact" || cmd == "speed")
    {
        let (project, rest, exact) = (std::fs::canonicalize(project)?, rest.to_vec(), cmd == "exact");
        return kaochbuan::deep_thread("main")
            .spawn(move || if exact { exact::run(&project, &rest) } else { speed::run(&project, &rest) })?
            .join()
            .expect("thread");
    }
    let [_, cmd, project, scenarios, rest @ ..] = &args[..] else {
        bail!(
            "usage: rust-vm-bench <ra|cargo> <project> <scenarios.json> [options]\n  \
               ra    [iterations] [--deps]\n  cargo <iterations> <target-dir> <cargo args...>\n\
               or    rust-vm-bench exact <corpus> [filter] [--ra] [--il] [--mir]\n\
               or    rust-vm-bench speed <corpus> [filter] [--il]\n\
               or    rust-vm-bench types <project> [crate]"
        );
    };
    let project = std::fs::canonicalize(Path::new(project))?;
    let scenarios: Vec<Scenario> = serde_json::from_str(&std::fs::read_to_string(scenarios)?)?;
    match cmd.as_str() {
        "ra" => ra_bench::run(&project, &scenarios, rest),
        "cargo" => cargo_bench::run(&project, &scenarios, rest),
        _ => bail!("unknown command: {cmd}"),
    }
}
