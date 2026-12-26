//! Expressions whose type rust-analyzer does not find, in the local code of a project: the VM cannot run them.
use std::{
    path::Path,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
};

use hir::{Crate, DefWithBody, InFile};
use hir_def::{DefWithBodyId, expr_store::Body};
use hir_ty::{InferBodyId, InferenceResult};
use ide_db::{RootDatabase, base_db::SourceDatabase};

use crate::ra_bench::{Front, functions, load};

/// Only the threads of `run`, which finish before the database, receive these values.
struct Share<T>(T);
unsafe impl<T> Send for Share<T> {}
unsafe impl<T> Sync for Share<T> {}

pub fn run(project: &Path, filter: &str) -> anyhow::Result<()> {
    let Front { db, vfs, .. } = load(project)?;
    let bodies = hir::attach_db(&db, || {
        let locals = Crate::all(&db).into_iter().filter(|k| {
            k.origin(&db).is_local() && k.display_name(&db).is_some_and(|n| n.to_string().contains(filter))
        });
        Share(
            locals
                .flat_map(|k| k.modules(&db))
                .flat_map(|m| functions(&db, m))
                .filter_map(|f| Some((f, DefWithBodyId::try_from(DefWithBody::from(f)).ok()?)))
                .collect::<Vec<_>>(),
        )
    });
    let (next, found, vfs) = (AtomicUsize::new(0), Mutex::new(vec![]), Share(vfs));
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8);
    std::thread::scope(|s| {
        for _ in 0..threads {
            let (db, bodies, next, found, vfs) = (Share(db.clone()), &bodies, &next, &found, &vfs);
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, move || {
                    let db = db;
                    let db: &RootDatabase = &db.0;
                    hir::attach_db(db, || {
                        while let Some((f, id)) = bodies.0.get(next.fetch_add(1, Relaxed)) {
                            if let Some(x) = unknown(db, &vfs.0, *id) {
                                found.lock().unwrap().push(format!("{x}  [{}]", f.name(db).as_str()));
                            }
                        }
                    });
                })
                .expect("analysis thread");
        }
    });
    let mut found = found.into_inner().unwrap();
    found.sort();
    for f in &found {
        println!("{f}");
    }
    println!("summary: {} functions, {} with an unknown type", bodies.0.len(), found.len());
    Ok(())
}

/// The first expression of unknown type, with its place and its text.
fn unknown(db: &RootDatabase, vfs: &vfs::Vfs, id: DefWithBodyId) -> Option<String> {
    let infer = InferenceResult::of(db, InferBodyId::from(id));
    let bad: Vec<_> = infer.expression_types().filter(|(_, t)| t.references_non_lt_error()).map(|x| x.0).collect();
    if bad.is_empty() {
        return None;
    }
    let (_, map) = Body::with_source_map(db, id);
    let place = |e| {
        let InFile { file_id, value } = map.expr_syntax(e).ok()?;
        let node = value.syntax_node_ptr().to_node(&file_id.parse_or_expand(db));
        let real = InFile::new(file_id, &node).original_file_range_rooted(db);
        let file = real.file_id.file_id(db);
        let line = db.file_text(file).text(db)[..real.range.start().into()].lines().count().max(1);
        let text: String =
            node.text().to_string().split_whitespace().collect::<Vec<_>>().join(" ").chars().take(110).collect();
        Some((node.text().len(), format!("{}:{line}: {text}", vfs.file_path(file))))
    };
    // The shortest one is usually the cause of the others.
    Some(bad.into_iter().filter_map(place).min().map_or("(no text)".into(), |x| x.1))
}
