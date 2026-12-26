//! Watching the sources, and `cargo check` in the background.
use std::{
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::mpsc::{Receiver, RecvTimeoutError, channel},
    time::{Duration, Instant},
};

use notify::{EventKind, RecursiveMode, Watcher};

/// An editor writes a file in several steps: wait for this much silence before reading.
const QUIET: Duration = Duration::from_millis(5);
/// Pause without modification before `cargo check`.
const CHECK: Duration = Duration::from_millis(500);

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
    check: Option<Check>,
}

/// `cargo check`, started again after each pause; a new modification cancels the pass in progress.
struct Check {
    project: PathBuf,
    due: Option<Instant>,
    running: Option<Child>,
}
impl Check {
    fn cancel(&mut self) {
        self.due = Some(Instant::now() + CHECK);
        if let Some(mut c) = self.running.take() {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
    /// Starts or collects `cargo check`; returns the delay before the next look.
    fn tick(&mut self) -> Duration {
        if let Some(c) = &mut self.running {
            match c.try_wait() {
                Ok(None) => return Duration::from_millis(50),
                Ok(Some(s)) if !s.success() => {
                    eprintln!("[kaochbuan] cargo check rejects this code (see above): running it may not work");
                }
                _ => {}
            }
            self.running = None;
        }
        match self.due {
            None => Duration::from_secs(3600),
            Some(d) if d > Instant::now() => d - Instant::now(),
            Some(_) => {
                self.due = None;
                self.running = Command::new("cargo")
                    .args(["check", "--quiet", "--message-format=short"])
                    .current_dir(&self.project)
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .spawn()
                    .map_err(|e| eprintln!("[kaochbuan] cargo check: {e}"))
                    .ok();
                Duration::from_millis(50)
            }
        }
    }
}

impl Sources {
    pub fn new(project: &Path, dirs: &[PathBuf], check: bool) -> notify::Result<Sources> {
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
        Ok(Sources {
            project: project.to_owned(),
            events,
            watcher: w,
            check: check.then(|| Check { project: project.to_owned(), due: None, running: None }),
        })
    }
    /// Waits for the next burst of modifications.
    pub fn next(&mut self, wanted: impl Fn(&Path) -> bool) -> (Vec<PathBuf>, Instant) {
        let first = loop {
            let wait = self.check.as_mut().map_or(Duration::from_secs(3600), Check::tick);
            match self.events.recv_timeout(wait) {
                Ok(p) if wanted(&p) => break p,
                Ok(_) | Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => std::thread::sleep(Duration::from_secs(3600)),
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
        if let Some(c) = &mut self.check {
            c.cancel();
        }
        (all, seen)
    }
}
