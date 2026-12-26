//! What a crate needs to become a test program: rustc does it with `--test`.
use base_db::{Crate, SourceDatabase};
use cfg::CfgAtom;
use ide_db::RootDatabase;
use intern::{Symbol, sym};
use salsa::Setter;

/// Turns on `cfg(test)` for this crate only: those that it uses are built without it, as cargo does.
pub fn enable(db: &mut RootDatabase, k: Crate) {
    let mut options = k.cfg_options(db).clone();
    options.insert_atom(sym::test);
    k.set_cfg_options(db).to(options);
}
pub fn has_feature(db: &RootDatabase, k: Crate, name: &str) -> bool {
    k.cfg_options(db).check_atom(&CfgAtom::KeyValue { key: sym::feature, value: Symbol::intern(name) })
}
/// Adds this text to the root module of the crate.
pub fn append(db: &mut RootDatabase, k: Crate, text: &str) {
    let file = k.data(db).root_file_id;
    let all = format!("{}\n{text}", db.file_text(file).text(db));
    db.set_file_text(file, &all);
}
