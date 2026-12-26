//! Watching the sources.
use std::{
    path::{Path, PathBuf},
    sync::mpsc::{Receiver, RecvTimeoutError, channel},
    time::{Duration, Instant},
};

use notify::{EventKind, RecursiveMode, Watcher};

/// An editor writes a file in several steps: wait for this much silence before reading.
const QUIET: Duration = Duration::from_millis(5);

/// Folder of the root not to watch: too large, and without sources.
pub fn skipped(d: &Path) -> bool {
    d.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with('.') || matches!(n, "target" | "node_modules"))
}

/// Rust files of a folder and its subfolders.
pub fn rust_files(dir: &Path, f: &mut dyn FnMut(PathBuf)) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        match e.file_type() {
            Ok(t) if t.is_dir() => {
                if !skipped(&p) {
                    rust_files(&p, f);
                }
            }
            Ok(_) if p.extension().is_some_and(|e| e == "rs") => f(p),
            _ => {}
        }
    }
}

pub struct Sources {
    project: PathBuf,
    events: Receiver<PathBuf>,
    watcher: notify::RecommendedWatcher,
}

impl Sources {
    pub fn new(project: &Path, dirs: &[PathBuf]) -> notify::Result<Sources> {
        let (tx, events) = channel();
        let mut w = notify::recommended_watcher(move |e: notify::Result<notify::Event>| {
            let Ok(e) = e else { return };
            if matches!(e.kind, EventKind::Access(_)) {
                return;
            }
            for p in e.paths {
                let _ = tx.send(p);
            }
        })?;
        // The root without its subfolders, because of `target`.
        w.watch(project, RecursiveMode::NonRecursive)?;
        for d in dirs {
            w.watch(d, RecursiveMode::Recursive)?;
        }
        Ok(Sources { project: project.to_owned(), events, watcher: w })
    }
    /// Waits for the next burst of modifications. `None`: nothing changed `within` this time.
    pub fn next(
        &mut self,
        within: Option<Duration>,
        wanted: impl Fn(&Path) -> bool,
    ) -> Option<(Vec<PathBuf>, Instant)> {
        let end = within.map(|d| Instant::now() + d);
        let first = loop {
            let left = end.map_or(Duration::from_secs(3600), |e| e.saturating_duration_since(Instant::now()));
            match self.events.recv_timeout(left) {
                Ok(p) if wanted(&p) => break p,
                Ok(_) => {}
                Err(RecvTimeoutError::Timeout) if end.is_some() => return None,
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => std::thread::sleep(left),
            }
        };
        let seen = Instant::now();
        let mut all = vec![first];
        while let Ok(p) = self.events.recv_timeout(QUIET) {
            if wanted(&p) {
                all.push(p);
            }
        }
        all.sort();
        all.dedup();
        // New folder at the root.
        for d in all.iter().filter(|p| p.parent() == Some(&*self.project) && p.is_dir() && !skipped(p)) {
            let _ = self.watcher.watch(d, RecursiveMode::Recursive);
        }
        crate::check::changed();
        Some((all, seen))
    }
}
