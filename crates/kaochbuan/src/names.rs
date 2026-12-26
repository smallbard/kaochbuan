//! Name resolution with several threads. This is the largest part of the first launch: hundreds of crates to read,
//! each of which waits only for its dependencies.
use std::{
    collections::{BinaryHeap, HashMap, HashSet},
    sync::{Condvar, Mutex},
};

use base_db::{Crate, SourceDatabase, all_crates};
use hir_ty::method_resolution::TraitImpls;
use ide_db::RootDatabase;

/// Beyond this, each additional thread costs memory and gains almost nothing: the chain of dependencies dominates.
const MOST: usize = 8;
pub fn threads() -> usize {
    std::env::var("KAO_THREADS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()).min(MOST))
}

/// Applies `f` to all the elements, with several threads, each with its own handle on the database.
pub fn each<T: Sync, R: Send>(
    db: &RootDatabase,
    all: &[T],
    f: impl Fn(&RootDatabase, &T) -> Option<R> + Sync,
) -> Vec<R> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        let work: Vec<_> = (0..threads().min(all.len()))
            .map(|_| {
                let (db, next, f) = (db.clone(), &next, &f);
                crate::deep_thread("reading")
                    .spawn_scoped(s, move || {
                        let mut out = vec![];
                        while let Some(x) = all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                            out.extend(f(&db, x));
                        }
                        out
                    })
                    .expect("thread")
            })
            .collect();
        work.into_iter().flat_map(|t| t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    })
}

/// Crates this binary needs, dependencies first. The others will not be used: resolving them would double the work.
pub fn used(db: &RootDatabase, bin: Option<&str>) -> Vec<Crate> {
    let mut used = HashSet::new();
    let all = all_crates(db);
    for k in all.iter() {
        if !k.data(db).origin.is_local() {
            continue;
        }
        let Some(name) = k.extra_data(db).display_name.as_ref().map(|n| n.canonical_name().as_str().replace('-', "_"))
        else {
            continue;
        };
        if bin.map_or(!name.starts_with("build_script"), |b| b.replace('-', "_") == name) {
            used.extend(k.transitive_deps(db));
        }
    }
    all.iter().copied().filter(|k| used.contains(k)).collect()
}

struct State {
    ready: BinaryHeap<(u64, usize)>,
    waits: Vec<usize>,
    left: usize,
}
/// Lets the others finish waiting, even if this thread panics.
struct Stop<'a>(&'a Mutex<State>, &'a Condvar);
impl Drop for Stop<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.lock().unwrap_or_else(|e| e.into_inner()).left = 0;
            self.1.notify_all();
        }
    }
}

/// Resolves the names of the crates of this binary, and looks up their trait `impl`s.
pub fn resolve(db: &RootDatabase, bin: Option<&str>) {
    let all = used(db, bin);
    let n = threads().min(all.len());
    if n < 2 {
        return;
    }
    let place: HashMap<Crate, usize> = all.iter().enumerate().map(|(i, k)| (*k, i)).collect();
    let deps: Vec<HashSet<usize>> = all
        .iter()
        .map(|k| k.data(db).dependencies.iter().filter_map(|d| place.get(&d.crate_id).copied()).collect())
        .collect();
    let mut users = vec![vec![]; all.len()];
    for (i, d) in deps.iter().enumerate() {
        for d in d {
            users[*d].push(i);
        }
    }
    // Work that remains to be done after each one, from the size of the sources: the longest chain first.
    let mut sizes: HashMap<_, u64> = HashMap::new();
    let mut rank: Vec<u64> = all
        .iter()
        .map(|k| {
            let root = db.file_source_root(k.data(db).root_file_id).source_root_id(db);
            *sizes.entry(root).or_insert_with(|| {
                db.source_root(root).source_root(db).iter().map(|f| db.file_text(f).text(db).len() as u64).sum()
            })
        })
        .collect();
    for i in (0..all.len()).rev() {
        rank[i] += users[i].iter().map(|u| rank[*u]).max().unwrap_or(0);
    }
    let state = Mutex::new(State {
        ready: (0..all.len()).filter(|i| deps[*i].is_empty()).map(|i| (rank[i], i)).collect(),
        waits: deps.iter().map(HashSet::len).collect(),
        left: all.len(),
    });
    let more = Condvar::new();
    std::thread::scope(|s| {
        for _ in 0..n {
            let (db, all, users, rank, state, more) = (db.clone(), &all, &users, &rank, &state, &more);
            crate::deep_thread("names")
                .spawn_scoped(s, move || {
                    hir_ty::attach_db(&db, || {
                        let _stop = Stop(state, more);
                        loop {
                            let i = {
                                let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                                loop {
                                    if st.left == 0 {
                                        return;
                                    }
                                    if let Some((_, i)) = st.ready.pop() {
                                        break i;
                                    }
                                    st = more.wait(st).unwrap_or_else(|e| e.into_inner());
                                }
                            };
                            hir_def::nameres::crate_def_map(&db, all[i]);
                            {
                                let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                                st.left = st.left.saturating_sub(1);
                                for u in &users[i] {
                                    st.waits[*u] -= 1;
                                    if st.waits[*u] == 0 {
                                        st.ready.push((rank[*u], *u));
                                    }
                                }
                                more.notify_all();
                            }
                            let _ = TraitImpls::for_crate(&db, all[i]);
                        }
                    });
                })
                .expect("thread");
        }
    });
}
