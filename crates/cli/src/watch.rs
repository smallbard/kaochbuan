//! Surveillance des sources, et `cargo check` en arrière-plan.
use std::{path::{Path, PathBuf}, process::{Child, Command, Stdio}, sync::mpsc::{Receiver, RecvTimeoutError, channel}, time::{Duration, Instant}};

use notify::{EventKind, RecursiveMode, Watcher};

/// Un éditeur écrit un fichier en plusieurs fois : on attend ce silence avant de lire.
const QUIET: Duration = Duration::from_millis(5);
/// Pause sans modification avant `cargo check`.
const CHECK: Duration = Duration::from_millis(500);

/// Dossier de la racine à ne pas surveiller : trop gros, et sans source.
pub fn skipped(d: &Path) -> bool { d.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with('.') || matches!(n, "target" | "node_modules")) }

pub struct Sources { project: PathBuf, events: Receiver<PathBuf>, watcher: notify::RecommendedWatcher, check: Option<Check> }

/// `cargo check`, relancé après chaque pause ; une nouvelle modification annule le passage en cours.
struct Check { project: PathBuf, due: Option<Instant>, running: Option<Child> }
impl Check {
    fn cancel(&mut self) {
        self.due = Some(Instant::now() + CHECK);
        if let Some(mut c) = self.running.take() { let _ = c.kill(); let _ = c.wait(); }
    }
    /// Lance ou relève `cargo check` ; renvoie le délai avant le prochain regard.
    fn tick(&mut self) -> Duration {
        if let Some(c) = &mut self.running {
            match c.try_wait() {
                Ok(None) => return Duration::from_millis(50),
                Ok(Some(s)) if !s.success() => eprintln!("[kaochbuan] cargo check refuse ce code (voir ci-dessus) : son exécution n'est pas garantie"),
                _ => {}
            }
            self.running = None;
        }
        match self.due {
            None => Duration::from_secs(3600),
            Some(d) if d > Instant::now() => d - Instant::now(),
            Some(_) => {
                self.due = None;
                self.running = Command::new("cargo").args(["check", "--quiet", "--message-format=short"]).current_dir(&self.project).stdin(Stdio::null()).stdout(Stdio::null()).spawn().map_err(|e| eprintln!("[kaochbuan] cargo check : {e}")).ok();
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
            if matches!(e.kind, EventKind::Access(_)) { return; }
            for p in e.paths { let _ = tx.send(p); }
        })?;
        // La racine sans ses sous-dossiers, à cause de `target`.
        w.watch(project, RecursiveMode::NonRecursive)?;
        for d in dirs { w.watch(d, RecursiveMode::Recursive)?; }
        Ok(Sources { project: project.to_owned(), events, watcher: w, check: check.then(|| Check { project: project.to_owned(), due: None, running: None }) })
    }
    /// Attend la prochaine salve de modifications.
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
        while let Ok(p) = self.events.recv_timeout(QUIET) { if wanted(&p) { all.push(p); } }
        all.sort();
        all.dedup();
        // Nouveau dossier à la racine.
        for d in all.iter().filter(|p| p.parent() == Some(&*self.project) && p.is_dir() && !skipped(p)) { let _ = self.watcher.watch(d, RecursiveMode::Recursive); }
        if let Some(c) = &mut self.check { c.cancel(); }
        (all, seen)
    }
}
