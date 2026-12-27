//! Memory of the analysis. rust-analyzer keeps everything it has read until the next modification: `Machine::tidy`
//! simulates one for it. Here, when to do it.
use std::{
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    time::Duration,
};

use ide_db::RootDatabase;

use crate::runtime::{machine::Machine, sync::Thread};

/// With `--eco`, memory gained by the process before a new cleanup.
const STEP: usize = 400 << 20;

/// Resident memory of the process, in bytes.
fn resident() -> usize {
    std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| s.split(' ').nth(1)?.parse::<usize>().ok())
        .unwrap_or(0)
        * 4096
}

/// Resolves the names of the binary crate by crate, with a cleanup from time to time: all at once, it is the first
/// memory peak of the launch.
pub fn resolve(db: &mut RootDatabase, bin: Option<&str>) {
    let used = crate::front::names::used(db, bin);
    let mut last = resident();
    // The dependencies come before the crates that use them.
    for k in used {
        hir_ty::attach_db(db, || {
            hir_def::nameres::crate_def_map(db, k);
        });
        if resident() < last + STEP {
            continue;
        }
        forget(db);
        last = resident();
    }
    forget(db);
}
fn forget(db: &mut RootDatabase) {
    salsa::Database::synthetic_write(db, salsa::Durability::LOW);
    trim();
}
/// Gives back to the system what it can take.
pub(crate) fn trim() {
    unsafe {
        libc::malloc_trim(0);
    }
    crate::front::texts::release();
}

/// Cleanup during translation, with `--eco`.
struct Economy {
    db: *mut RootDatabase,
    last: AtomicUsize,
}

/// When to clean up.
#[derive(Default)]
pub struct Upkeep {
    /// Functions translated at their first call.
    translated: AtomicUsize,
    economy: Option<Economy>,
}
impl Upkeep {
    pub fn translated(&self) -> usize {
        self.translated.load(Relaxed)
    }
}

impl<'db> Machine<'db> {
    /// Also cleans up during the launch: less memory, but a longer launch.
    ///
    /// # Safety
    /// Like `reload`, as long as the machine exists.
    pub unsafe fn with_economy(mut self: Box<Self>, db: *mut RootDatabase) -> Box<Self> {
        self.upkeep.economy = Some(Economy { db, last: AtomicUsize::new(resident()) });
        self
    }
    /// Before a translation: cleanup if the memory has grown a lot since the last one.
    pub(crate) fn relieve(&self, t: &Thread) {
        let n = self.upkeep.translated.fetch_add(1, Relaxed);
        let Some(e) = &self.upkeep.economy else { return };
        if n % 64 != 0 || t.busy.get() != 0 || resident() < e.last.load(Relaxed) + STEP {
            return;
        }
        // A single thread takes care of it.
        e.last.store(usize::MAX - STEP, Relaxed);
        self.outside(|| unsafe {
            self.tidy(e.db);
        });
        e.last.store(resident(), Relaxed);
    }
    /// Cleans up at the end of the launch, then each time the program has translated a lot of code again.
    /// Never returns: to be started in its own thread.
    ///
    /// # Safety
    /// Like `reload`, as long as the machine exists.
    pub unsafe fn keep_tidy(&self, db: *mut RootDatabase) -> ! {
        std::thread::sleep(Duration::from_secs(3));
        // Functions translated at the last pass, and at the last cleanup.
        let (mut before, mut done) = (self.upkeep.translated(), None);
        loop {
            std::thread::sleep(Duration::from_secs(2));
            let n = self.upkeep.translated();
            // During a burst of translations, what was just forgotten would be read again at once.
            if n - before < 50 && done.is_none_or(|d| n - d >= 500) {
                // The second pass takes what the first one made useless.
                for _ in 0..2 {
                    while !unsafe { self.tidy(db) } {
                        std::thread::sleep(Duration::from_millis(100));
                    }
                }
                done = Some(n);
            }
            before = n;
        }
    }
}
