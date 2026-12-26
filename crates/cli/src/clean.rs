//! `kaochbuan clean`: empties the cache shared by all projects.
use std::{
    collections::HashSet,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
};

use anyhow::{Context, bail};
use kaochbuan::project::{cache, exclusive};

/// What can be made again. The rest is not ours, or serves processes that run: `KAO_CACHE` can be any folder.
const CONTENT: [&str; 4] = ["cargo", "c", "out", "profiles"];

pub fn main() -> anyhow::Result<()> {
    let dir = cache();
    let there: Vec<PathBuf> = CONTENT.iter().map(|n| dir.join(n)).filter(|p| p.is_dir()).collect();
    if there.is_empty() {
        eprintln!("[kaochbuan] {}: nothing to delete", dir.display());
        return Ok(());
    }
    // Until the end: a program launched meanwhile waits.
    let Some(_alone) = exclusive().with_context(|| dir.display().to_string())? else {
        bail!("{} is in use: end the programs that kaochbuan runs, then `kaochbuan stop`", dir.display())
    };
    let mut seen = HashSet::new();
    let freed: u64 = there.iter().map(|p| size(p, &mut seen)).sum();
    for p in &there {
        std::fs::remove_dir_all(p).with_context(|| p.display().to_string())?;
    }
    eprintln!("[kaochbuan] {}: {} deleted", dir.display(), human(freed));
    Ok(())
}

/// Space taken on the disk; a file that has several names counts once.
fn size(p: &Path, seen: &mut HashSet<(u64, u64)>) -> u64 {
    let Ok(m) = p.symlink_metadata() else { return 0 };
    if !seen.insert((m.dev(), m.ino())) {
        return 0;
    }
    let inside = if m.is_dir() {
        std::fs::read_dir(p).into_iter().flatten().flatten().map(|e| size(&e.path(), seen)).sum()
    } else {
        0
    };
    m.blocks() * 512 + inside
}
fn human(bytes: u64) -> String {
    match bytes as f64 / 1e6 {
        m if m >= 1000.0 => format!("{:.1} GB", m / 1000.0),
        m => format!("{m:.0} MB"),
    }
}
