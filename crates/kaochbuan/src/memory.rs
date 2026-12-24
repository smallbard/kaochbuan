//! Mémoire de l'analyse. rust-analyzer garde tout ce qu'il a lu jusqu'à la modification suivante : `Machine::tidy`
//! lui en simule une. Ici, quand le faire.
use std::{sync::atomic::{AtomicUsize, Ordering::Relaxed}, time::Duration};

use ide_db::RootDatabase;

use crate::{interp::Machine, sync::Thread};

/// Avec `--eco`, mémoire gagnée par le processus avant un nouveau ménage.
const STEP: usize = 400 << 20;

/// Mémoire résidente du processus, en octets.
fn resident() -> usize { std::fs::read_to_string("/proc/self/statm").ok().and_then(|s| s.split(' ').nth(1)?.parse::<usize>().ok()).unwrap_or(0) * 4096 }

/// Résout les noms du binaire crate par crate, avec un ménage de temps en temps : d'un seul coup, c'est le premier pic
/// de mémoire du lancement.
pub fn resolve(db: &mut RootDatabase, bin: Option<&str>) {
    let all: Vec<_> = base_db::all_crates(db).to_vec();
    let mut used = std::collections::HashSet::new();
    for k in &all {
        if !k.data(db).origin.is_local() { continue; }
        let Some(name) = k.extra_data(db).display_name.as_ref().map(|n| n.canonical_name().as_str().replace('-', "_")) else { continue };
        // Les autres crates ne serviront pas : les résoudre doublerait le travail.
        if bin.map_or(!name.starts_with("build_script"), |b| b.replace('-', "_") == name) { used.extend(k.transitive_deps(db)); }
    }
    let mut last = resident();
    // Les dépendances viennent avant les crates qui les utilisent.
    for k in all.into_iter().filter(|k| used.contains(k)) {
        hir_ty::attach_db(db, || { hir_def::nameres::crate_def_map(db, k); });
        if resident() < last + STEP { continue; }
        forget(db);
        last = resident();
    }
    forget(db);
}
fn forget(db: &mut RootDatabase) {
    salsa::Database::synthetic_write(db, salsa::Durability::LOW);
    unsafe { libc::malloc_trim(0); }
}

/// Ménage pendant la traduction, avec `--eco`.
pub struct Economy { db: *mut RootDatabase, last: AtomicUsize }

impl<'db> Machine<'db> {
    /// Fait aussi le ménage pendant le lancement : moins de mémoire, mais un lancement plus long.
    ///
    /// # Safety
    /// Comme `reload`, tant que la machine existe.
    pub unsafe fn with_economy(mut self: Box<Self>, db: *mut RootDatabase) -> Box<Self> {
        self.economy = Some(Economy { db, last: AtomicUsize::new(resident()) });
        self
    }
    /// Avant une traduction : ménage si la mémoire a beaucoup grandi depuis le dernier.
    pub(crate) fn relieve(&self, t: &Thread) {
        let n = self.translated.fetch_add(1, Relaxed);
        let Some(e) = &self.economy else { return };
        if n % 64 != 0 || t.busy.get() != 0 || resident() < e.last.load(Relaxed) + STEP { return; }
        // Un seul thread s'en charge.
        e.last.store(usize::MAX - STEP, Relaxed);
        self.outside(|| { unsafe { self.tidy(e.db); } });
        e.last.store(resident(), Relaxed);
    }
    /// Fait le ménage à la fin du lancement, puis chaque fois que le programme a encore traduit beaucoup de code.
    /// Ne revient jamais : à lancer dans son propre thread.
    ///
    /// # Safety
    /// Comme `reload`, tant que la machine existe.
    pub unsafe fn keep_tidy(&self, db: *mut RootDatabase) -> ! {
        std::thread::sleep(Duration::from_secs(3));
        // Fonctions traduites au dernier passage, et au dernier ménage.
        let (mut before, mut done) = (self.translated.load(Relaxed), None);
        loop {
            std::thread::sleep(Duration::from_secs(2));
            let n = self.translated.load(Relaxed);
            // Pendant une rafale de traductions, on relirait aussitôt ce qu'on vient d'oublier.
            if n - before < 50 && done.is_none_or(|d| n - d >= 500) {
                // Le second passage prend ce que le premier a rendu inutile.
                for _ in 0..2 { while !unsafe { self.tidy(db) } { std::thread::sleep(Duration::from_millis(100)); } }
                done = Some(n);
            }
            before = n;
        }
    }
}
