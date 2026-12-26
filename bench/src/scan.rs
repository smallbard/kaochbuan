//! Macro calls that rust-analyzer does not resolve, in the whole project and its dependencies.
use std::path::Path;

use hir::{Crate, DefWithBody};
use hir_def::{
    DefWithBodyId,
    expr_store::{Body, ExpressionStoreDiagnostics},
};

use crate::ra_bench::{Front, functions, load};

pub fn run(project: &Path) -> anyhow::Result<()> {
    let Front { db, .. } = load(project)?;
    hir::attach_db(&db, || {
        for krate in Crate::all(&db) {
            for m in krate.modules(&db) {
                for f in functions(&db, m) {
                    let Ok(id) = DefWithBodyId::try_from(DefWithBody::from(f)) else { continue };
                    let (_, map) = Body::with_source_map(&db, id);
                    for d in map.diagnostics() {
                        if let ExpressionStoreDiagnostics::UnresolvedMacroCall { path, .. } = d {
                            println!(
                                "{}::{}  {:?}",
                                krate.display_name(&db).map_or("?".into(), |n| n.to_string()),
                                f.name(&db).as_str(),
                                path.segments().last().map(|n| n.as_str().to_owned())
                            );
                        }
                    }
                }
            }
        }
    });
    Ok(())
}
