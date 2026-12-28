//! Code that runs before `main`: the functions whose address a static places in the section `.init_array`, as the crates
//! `inventory` and `ctor` do. The system calls them for a real program; here, `Machine::main` does.
//!
//! No list of these statics exists. To look for them only where they can be, the search starts from the crates whose text
//! names this section, and goes through those that depend on them: the macros that make such statics come from there.
//!
//! `test --watch` asks for them after each modification. The queries below are therefore kept by salsa, which only does
//! again those that a modified file reaches.
use std::{collections::HashSet, sync::Mutex};

use base_db::{Crate, FileText, all_crates, relevant_crates};
use hir_def::{
    AssocItemId, DefWithBodyId, FunctionId, HasModule, Lookup, ModuleDefId, StaticId,
    expr_store::Body,
    nameres::{DefMap, crate_def_map},
    src::HasSource,
};
use hir_ty::db::HirDatabase;
use syntax::AstNode;

use crate::{
    Res,
    il::Inst,
    runtime::machine::{Fault, Machine},
};

const SECTION: &str = "\".init_array";

/// Files of the libraries that name the section, noted while their text is in memory.
static MARKS: Mutex<Vec<vfs::FileId>> = Mutex::new(vec![]);
pub(crate) fn mark(f: vfs::FileId, text: &str) {
    if text.contains(SECTION) {
        MARKS.lock().unwrap_or_else(|e| e.into_inner()).push(f);
    }
}

/// Does a file of this crate that satisfies `what` exist? Those of its folder, even if no `mod` reaches them.
fn mentions(db: &dyn HirDatabase, k: Crate, what: impl Fn(FileText) -> bool) -> bool {
    let root = db.source_root(db.file_source_root(k.data(db).root_file_id).source_root_id(db)).source_root(db);
    root.iter().any(|f| {
        let rust = root.path_for_file(&f).and_then(|p| p.name_and_extension()).is_some_and(|n| n.1 == Some("rs"));
        rust && what(db.file_text(f))
    })
}
#[salsa::tracked(returns(copy))]
fn names_section(db: &dyn HirDatabase, f: FileText) -> bool {
    f.text(db).contains(SECTION)
}
/// Does this crate contain the section in its own text?
#[salsa::tracked(returns(copy))]
fn makes_some(db: &dyn HirDatabase, k: Crate) -> bool {
    mentions(db, k, |f| names_section(db, f))
}
/// Dependencies that the text of this file names, by their rank.
#[salsa::tracked(returns(ref))]
fn named_there(db: &dyn HirDatabase, f: FileText, k: Crate) -> Box<[usize]> {
    let text = f.text(db);
    let all = k.data(db).dependencies.iter().enumerate();
    all.filter(|(_, d)| has_word(text, d.name.as_str())).map(|(i, _)| i).collect()
}
/// Does this word appear there?
fn has_word(text: &str, word: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(word).any(|(i, _)| !text[..i].ends_with(part) && !text[i + word.len()..].starts_with(part))
}

/// Crates of the program `main` that can contain such statics, in the order in which the linker reads them: a crate
/// comes before those that it uses.
fn crates(db: &dyn HirDatabase, main: Crate) -> Vec<Crate> {
    let marked: HashSet<Crate> = {
        let files = MARKS.lock().unwrap_or_else(|e| e.into_inner());
        files.iter().flat_map(|f| relevant_crates(db, *f).iter().copied()).collect()
    };
    // The dependencies come first in this list.
    let mut can = HashSet::new();
    for k in all_crates(db).iter().copied() {
        let d = k.data(db);
        if d.origin.is_lang() {
            continue;
        }
        // Its own statics would be for the compiler. But if it names the section, it makes some where it is used.
        if d.target_kind.is_proc_macro() {
            if marked.contains(&k) || d.origin.is_local() && makes_some(db, k) {
                can.insert(k);
            }
            continue;
        }
        if d.dependencies.iter().any(|d| can.contains(&d.crate_id))
            || marked.contains(&k)
            || d.origin.is_local() && makes_some(db, k)
        {
            can.insert(k);
        }
    }
    if !can.contains(&main) {
        return vec![];
    }
    // rustc does not link a dependency that the code never names, such as one that only the tests need.
    let mut linked = HashSet::from([main]);
    let mut order = vec![];
    for k in all_crates(db).iter().rev().copied().filter(|k| can.contains(k)) {
        if !linked.contains(&k) {
            continue;
        }
        if k.data(db).target_kind.is_proc_macro() {
            continue;
        }
        order.push(k);
        for (i, d) in k.data(db).dependencies.iter().enumerate().filter(|(_, d)| can.contains(&d.crate_id)) {
            if !linked.contains(&d.crate_id) && mentions(db, k, |f| named_there(db, f, k).contains(&i)) {
                linked.insert(d.crate_id);
            }
        }
    }
    order
}
/// Priority of a static of this section: `.init_array.100` comes before `.init_array`.
fn priority(db: &dyn HirDatabase, s: StaticId) -> Option<u32> {
    let all = crate::front::find::attrs(db, s.krate(db), &s.lookup(db).source(db).value);
    let section = all.iter().find(|a| a.contains("link_section"))?;
    let rest = section.split_once(SECTION)?.1;
    Some(rest.trim_start_matches('.').split('"').next().and_then(|n| n.parse().ok()).unwrap_or(u32::MAX))
}
/// Can the body of this function contain such a static? `ctor` puts its own inside the function that it is applied to,
/// which then comes from a macro, and `salsa` accepts functions declared in others. All the bodies would take too long to
/// read: the text decides.
#[salsa::tracked(returns(copy))]
fn can_hide(db: &dyn HirDatabase, f: FunctionId) -> bool {
    let src = f.lookup(db).source(db);
    let Some(body) = src.value.body() else { return false };
    let text = body.syntax().text().to_string();
    // The result of a macro often contains others, with any name.
    src.file_id.is_macro() && text.contains('!')
        || ["submit!", "ctor", "link_section"].iter().any(|w| text.contains(w))
        || text.split('#').skip(1).any(|a| a.trim_start().strip_prefix('[').is_some_and(own_attribute))
}
/// Is this attribute, without its `#[`, something else than one of the usual ones of rustc?
fn own_attribute(a: &str) -> bool {
    const PLAIN: [&str; 14] = [
        "allow",
        "cfg",
        "cfg_attr",
        "derive",
        "doc",
        "expect",
        "inline",
        "must_use",
        "non_exhaustive",
        "repr",
        "rustfmt",
        "test",
        "track_caller",
        "warn",
    ];
    let name = a.trim_start().split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap_or_default();
    !PLAIN.contains(&name)
}
#[salsa::tracked(returns(ref))]
fn statics_of(db: &dyn HirDatabase, k: Crate) -> Box<[(u32, StaticId)]> {
    let mut all = vec![];
    statics(db, crate_def_map(db, k), &mut all);
    all.into()
}
/// Statics of these modules, of their unnamed constants and of some functions: this is where macros hide them.
fn statics(db: &dyn HirDatabase, map: &DefMap, all: &mut Vec<(u32, StaticId)>) {
    for (_, m) in map.modules() {
        for d in m.scope.declarations() {
            match d {
                ModuleDefId::StaticId(s) => all.extend(priority(db, s).map(|n| (n, s))),
                ModuleDefId::FunctionId(f) if can_hide(db, f) => inside(db, f.into(), all),
                _ => {}
            }
        }
        let traits = m.scope.declarations().filter_map(|d| match d {
            ModuleDefId::TraitId(t) => Some(&t.trait_items(db).items),
            _ => None,
        });
        for (_, i) in m.scope.impls().map(|i| &i.impl_items(db).items).chain(traits).flatten() {
            if let AssocItemId::FunctionId(f) = *i
                && can_hide(db, f)
            {
                inside(db, f.into(), all);
            }
        }
        for c in m.scope.unnamed_consts() {
            inside(db, c.into(), all);
        }
    }
}
fn inside(db: &dyn HirDatabase, body: DefWithBodyId, all: &mut Vec<(u32, StaticId)>) {
    for (_, map) in Body::of(db, body).blocks(db) {
        statics(db, map, all);
    }
}

impl<'db> Machine<'db> {
    /// The statics whose functions must run before `main` in the program of this crate, in their order.
    pub fn before_main(&self, main: Crate) -> Vec<StaticId> {
        self.locked(|| self.listed(main))
    }
    fn listed(&self, main: Crate) -> Vec<StaticId> {
        let key = (self.changes.version(), main);
        if let Some((k, all)) = &*self.startup.borrow()
            && *k == key
        {
            return all.clone();
        }
        let db = self.cx.db;
        let mut all = vec![];
        for k in crates(db, main) {
            all.extend_from_slice(statics_of(db, k));
        }
        all.sort_by_key(|s| s.0);
        let all: Vec<StaticId> = all.into_iter().map(|s| s.1).collect();
        *self.startup.borrow_mut() = Some((key, all.clone()));
        all
    }
    /// Addresses of the functions of such a static: it contains one, or an array.
    pub(crate) fn startup_functions(&self, s: StaticId) -> Res<Vec<usize>> {
        let i = Inst::Static(s);
        let p = self.constant(i)?;
        let n = self.code(self.entry(i))?.ret / size_of::<usize>();
        Ok(unsafe { std::slice::from_raw_parts(p as *const usize, n) }.to_vec())
    }
    /// Runs what comes before `main`.
    pub(crate) fn start_up(&self, main: Crate, args: (i32, *const *const std::ffi::c_char)) -> Result<(), Fault> {
        for s in self.before_main(main) {
            let all = match self.locked(|| self.startup_functions(s)) {
                Ok(all) => all,
                Err(e) => {
                    eprintln!("[kaochbuan] code before `main` that cannot run: {e}");
                    crate::runtime::diagnostics::note_trap(&format!("before `main`: {e}"));
                    continue;
                }
            };
            for f in all.into_iter().filter(|f| *f != 0) {
                type Start = extern "C" fn(i32, *const *const std::ffi::c_char, *const *const std::ffi::c_char);
                unsafe extern "C" {
                    static environ: *const *const std::ffi::c_char;
                }
                // Like the libc: a function without parameters ignores them.
                unsafe { std::mem::transmute::<usize, Start>(f)(args.0, args.1, environ) };
                if let Some(f) = self.thread().failed.take() {
                    return Err(f);
                }
            }
        }
        Ok(())
    }
}
