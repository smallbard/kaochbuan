//! What the translated code depends on, to keep it when the project becomes another version of itself.
//!
//! During the translation, each function notes the types, functions and constants it uses; they lead to the items of the
//! source files (see `source`). On a change, the text of the items gives what has to be translated again, without asking
//! rust-analyzer anything: its answers would cost as much as the translation. All of this is only read after a `fork`.
use std::{
    cell::{Cell, RefCell},
    collections::{HashMap, HashSet},
    hash::{DefaultHasher, Hash, Hasher},
};

use base_db::{Crate, SourceDatabase, relevant_crates};
use cfg::CfgOptions;
use hir_def::{
    AdtId, ConstId, DefWithBodyId, ExpressionStoreOwnerId, FunctionId, GenericDefId, HasModule, ItemContainerId,
    Lookup, TraitId, VariantId, expr_store::Body, nameres::crate_def_map,
};
use hir_expand::{HirFileId, MacroCallId, MacroDefKind};
use hir_ty::{
    InferBodyId,
    next_solver::{Const, ConstKind, DbInterner, SolverDefId, Ty, TyKind},
};
use rustc_type_ir::{
    AliasTyKind, TypeSuperVisitable, TypeVisitable, TypeVisitor,
    inherent::{BoundExistentialPredicates, IntoKind},
};
use span::ErasedFileAstId;
use syntax::SyntaxKind;
use triomphe::Arc;
use vfs::FileId;

use crate::{
    codegen::bytecode::Entry,
    il::Inst,
    reload::{
        Def, Place, holds,
        source::{self, Diff, Name, Table},
    },
    runtime::machine::Machine,
};

/// What a translation asked for.
pub enum Raw<'db> {
    Ty(Ty<'db>),
    Trait(TraitId),
    /// Function whose `impl Trait` was looked into.
    Hidden(FunctionId),
    Inst(Inst<'db>),
    /// Constant whose address, or value, is in the code.
    Value(Inst<'db>),
}
/// Notes of the translations in progress: one can start another, to compute a constant.
#[derive(Default)]
pub struct Recorder<'db> {
    pub on: Cell<bool>,
    stack: RefCell<Vec<Vec<Raw<'db>>>>,
}
impl<'db> Recorder<'db> {
    pub fn push(&self, r: impl FnOnce() -> Raw<'db>) {
        if self.on.get()
            && let Some(v) = self.stack.borrow_mut().last_mut()
        {
            v.push(r());
        }
    }
    pub fn during<T>(&self, f: impl FnOnce() -> T) -> (T, Vec<Raw<'db>>) {
        if !self.on.get() {
            return (f(), vec![]);
        }
        self.stack.borrow_mut().push(vec![]);
        let r = f();
        (r, self.stack.borrow_mut().pop().expect("pushed above"))
    }
}

/// A reference: its kind in the low bits, then a number.
type Ref = u32;
const SIG: u32 = 0;
const BODY: u32 = 1;
const CRATE: u32 = 2;
const TYPE: u32 = 3;
const FUNC: u32 = 4;
const VALUE: u32 = 5;
fn to(kind: u32, n: usize) -> Ref {
    (n as u32) << 3 | kind
}

/// A definition of the workspace.
struct Item {
    file: FileId,
    at: u32,
    krate: Crate,
    /// Its row in the table of the file, once known.
    row: u32,
    /// What designates it for rust-analyzer: numbers that another item of the same name could take.
    nodes: Vec<(HirFileId, ErasedFileAstId)>,
    /// Written in a body.
    inside: bool,
    /// Macros it calls whose result does not come only from its text, and a digest of this result.
    calls: Vec<(MacroCallId, Option<u64>)>,
    body_seen: bool,
}
struct Type {
    /// Definition and parameters, then types of the fields.
    refs: Box<[Ref]>,
    fields: Box<[Ref]>,
}
struct Func<'db> {
    entry: &'db Entry<'db>,
    print: u64,
    /// What designates it, then what its code uses, if it has been translated.
    refs: Box<[Ref]>,
    code: Option<Box<[Ref]>>,
}

#[derive(Default)]
pub struct Deps<'db> {
    items: Vec<Item>,
    item_of: HashMap<(HirFileId, ErasedFileAstId), u32>,
    body_of: HashMap<InferBodyId<'db>, Ref>,
    /// Files of the dependencies that the code uses. Without a file, any of the crate.
    outer: Vec<(Crate, Option<FileId>)>,
    outer_of: HashMap<(Crate, Option<FileId>), u32>,
    /// Files of each dependency that a `mod` leads to.
    reached: HashMap<Crate, HashSet<FileId>>,
    types: Vec<Type>,
    type_of: HashMap<Ty<'db>, u32>,
    funcs: Vec<Func<'db>>,
    func_of: HashMap<Inst<'db>, u32>,
    pending: Vec<Ty<'db>>,
    /// Types without anything of the workspace.
    outside: HashMap<Ty<'db>, bool>,
    digests: HashMap<MacroCallId, Option<u64>>,
    texts: HashMap<FileId, Arc<str>>,
    tables: HashMap<FileId, Table>,
    /// Crates of the files, once the sources are known.
    owners: HashMap<FileId, Vec<Crate>>,
}
/// Difference between two loaded projects, apart from the text of the workspace.
#[derive(Default)]
pub struct Delta {
    /// Crates that are no longer the same, with those that depend on them.
    pub lost: HashSet<Crate>,
    /// Their environment or their data files changed: their macros can give something else.
    pub env: HashSet<Crate>,
    /// Dependencies that they have more or less, or that are lost.
    pub names: Vec<(Crate, String)>,
    /// Dependencies whose sources did not change, but which are no longer compiled with the same options: the old and the new.
    pub options: Vec<(Crate, CfgOptions, CfgOptions)>,
    /// Crate of the workspace that becomes a test program: its options before and after.
    pub tests: Option<(Crate, CfgOptions, CfgOptions)>,
}
/// What remains valid.
pub struct Verdict<'db> {
    items: Vec<source::Fate>,
    crates: Vec<bool>,
    types: Vec<bool>,
    funcs: Vec<bool>,
    codes: Vec<bool>,
    values: Vec<bool>,
    clean: HashSet<u32>,
    pub stats: (usize, usize),
    _db: std::marker::PhantomData<&'db ()>,
}

/// The direct components of a type or a list: types, and constants that are not computed yet, such as `[u8; SIZE]`.
#[derive(Default)]
struct Kids<'db> {
    types: Vec<Ty<'db>>,
    consts: Vec<SolverDefId<'db>>,
}
impl<'db> TypeVisitor<DbInterner<'db>> for Kids<'db> {
    type Result = ();
    fn visit_ty(&mut self, t: Ty<'db>) {
        self.types.push(t);
    }
    fn visit_const(&mut self, c: Const<'db>) {
        if let ConstKind::Unevaluated(u) = c.kind() {
            self.consts.push(u.kind.def_id());
        }
        c.super_visit_with(self);
    }
}

impl<'db> Machine<'db> {
    /// From now on, notes what each function depends on.
    pub fn follow(&self) {
        self.cx.rec.on.set(true);
    }
    pub(crate) fn note(&self, e: &'db Entry<'db>, raw: Vec<Raw<'db>>) {
        if !self.cx.rec.on.get() {
            return;
        }
        let mut d = self.deps.borrow_mut();
        let mut code = vec![];
        for r in raw {
            match r {
                Raw::Ty(t) => code.push(d.ty(t)),
                Raw::Trait(t) => code.push(d.of_trait(self, t)),
                Raw::Hidden(f) => code.push(d.def(self, &Def::Fn(f)) | BODY),
                Raw::Inst(i) => code.push(d.func(self, i)),
                Raw::Value(i) => code.push(d.func(self, i) & !7 | VALUE),
            }
        }
        if let Some(o) = self.owner_of(&e.inst) {
            let r = d.def(self, &Def::Item(o));
            if r & 7 == SIG {
                code.push(r | BODY);
                d.calls_of_body(self, r >> 3, o);
            }
        }
        code.sort();
        code.dedup();
        let f = d.func(self, e.inst) >> 3;
        d.funcs[f as usize].code = Some(code.into());
    }
    fn owner_of(&self, i: &Inst<'db>) -> Option<InferBodyId<'db>> {
        let db = self.cx.db;
        Some(match *i {
            Inst::Fn(f, _) => f.into(),
            Inst::Closure(c, _) => c.loc(db).owner,
            Inst::Poll(c, ..) => c.loc(db).owner,
            Inst::Const(c, _) => c.into(),
            Inst::Static(s) => s.into(),
            Inst::Inline(o, ..) => o,
            Inst::Drop(_)
            | Inst::Ctor(..)
            | Inst::ClosurePtr(_)
            | Inst::CallShim { .. }
            | Inst::Derive(..)
            | Inst::StartPanic => return None,
        })
    }
    /// Completes the notes, while the sources they speak of are still known. `files`: those of the workspace.
    pub fn seal(&self, files: &[FileId]) {
        if !self.cx.rec.on.get() {
            return;
        }
        self.locked(|| {
            let now = self.texts(files);
            let mut d = self.deps.borrow_mut();
            let all: Vec<_> = self.entries.borrow().keys().copied().collect();
            for i in all {
                d.func(self, i);
            }
            for t in self
                .cx
                .layouts
                .borrow()
                .keys()
                .chain(self.vtables.borrow().keys())
                .chain(self.cx.futures.borrow().keys())
                .chain(self.type_ids.borrow().keys())
            {
                d.ty(*t);
            }
            for k in self.bodies.borrow().keys() {
                d.def(self, &Def::Item(self.owner(k)));
            }
            for c in self.cx.coroutines.borrow().keys() {
                d.def(self, &Def::Item(c.0.loc(self.cx.db).owner));
            }
            self.locations.each_owner(|o| {
                d.def(self, &Def::Item(o));
            });
            d.expand(self);
            if d.reached.is_empty() {
                d.reached = base_db::all_crates(self.cx.db)
                    .iter()
                    .filter(|k| !k.data(self.cx.db).origin.is_local())
                    .map(|k| (*k, reached(self.cx.db, *k)))
                    .collect();
            }
            let d = &mut *d;
            (d.outside, d.digests) = Default::default();
            source::refresh(&mut d.tables, &mut d.texts, &now);
            d.owners = owners(self.cx.db, now.iter().map(|x| x.0));
            for i in &mut d.items {
                if i.row == source::NONE
                    && let Some(t) = d.tables.get(&i.file)
                {
                    i.row = t.at(i.at);
                }
            }
        });
    }
    fn texts(&self, files: &[FileId]) -> Vec<(FileId, Arc<str>)> {
        files.iter().map(|f| (*f, self.cx.db.file_text(*f).text(self.cx.db).clone())).collect()
    }
    /// What remains valid now that rust-analyzer has the new sources. `None` if nothing was noted.
    pub(crate) fn judge(&self, files: &[FileId], kept: &HashSet<Crate>, delta: &Delta) -> Option<Verdict<'db>> {
        if !self.cx.rec.on.get() {
            return None;
        }
        let now = self.texts(files);
        let mut d = self.deps.borrow_mut();
        let new = source::changed(&d.texts, &now);
        let v = d.judge(self, &new, kept, delta);
        d.apply(&v, new, now);
        Some(v)
    }
    /// Stops noting: the project will no longer change that way.
    pub fn unfollow(&self) {
        self.cx.rec.on.set(false);
    }
    /// Print of a function noted before the `fork`, without rereading its source.
    pub(crate) fn known_print(&self, i: &Inst<'db>) -> Option<u64> {
        let d = self.deps.borrow();
        d.func_of.get(i).map(|n| d.funcs[*n as usize].print)
    }
}

/// Digest of the expansion of a macro. The last bit says that it can depend on `cfg(test)`.
/// `None` if the identity of the call already contains the result of others, such as `concat!(env!("A"))`: it would never
/// change.
fn digest_of(m: &Machine<'_>, c: MacroCallId) -> Option<u64> {
    let mut h = DefaultHasher::new();
    let l = c.loc(m.cx.db);
    if matches!(l.def.kind, MacroDefKind::BuiltInEager(..)) {
        let text = l.to_node(m.cx.db).value.text().to_string();
        // Those that only depend on this text do no harm.
        let harmless = ["stringify!", "concat!", "module_path!", "file!", "line!", "column!"]
            .iter()
            .map(|n| text.matches(n).count())
            .sum::<usize>();
        if text.matches('!').count() > harmless.max(1) {
            return None;
        }
    }
    let r = c.parse_macro_expansion(m.cx.db);
    r.value.0.syntax_node().text().for_each_chunk(|t| h.write(t.as_bytes()));
    r.err.is_some().hash(&mut h);
    Some(h.finish() & !1 | about_tests(m.cx.db, c).is_some() as u64)
}
/// Expansion of a macro, if it can depend on `cfg(test)`.
fn about_tests(db: &dyn hir_ty::db::HirDatabase, c: MacroCallId) -> Option<String> {
    let root = c.parse_macro_expansion(db).value.0.syntax_node();
    let tokens = || root.descendants_with_tokens().filter_map(|t| t.into_token());
    if !tokens().any(|t| t.text().starts_with("cfg")) {
        return None;
    }
    // Nothing separates the words there.
    let text = tokens().flat_map(|t| [t.text().to_owned(), " ".into()]).collect::<String>();
    source::speaks_of_tests(&text).then_some(text)
}
/// Its result can depend on something else than its text: a procedural macro, its position, a file or a variable that is
/// read, or `cfg(test)`.
fn reads(m: &Machine<'_>, c: MacroCallId) -> bool {
    matches!(c.loc(m.cx.db).def.kind, MacroDefKind::ProcMacro(..) | MacroDefKind::BuiltInEager(..))
        || placed(m.cx.db, c)
        || about_tests(m.cx.db, c).is_some()
}
/// Its result depends on its position, which moves with what precedes it.
fn placed(db: &dyn SourceDatabase, c: MacroCallId) -> bool {
    use hir_expand::builtin::BuiltinFnLikeExpander as B;
    let l = c.loc(db);
    match l.def.kind {
        MacroDefKind::BuiltIn(_, b) => matches!(b, B::Line | B::Column | B::File | B::ModulePath | B::Stringify),
        MacroDefKind::BuiltInEager(..) => {
            let text = l.to_node(db).value.text().to_string();
            ["line!", "column!", "file!", "module_path!", "stringify!"].iter().any(|n| text.contains(n))
        }
        _ => false,
    }
}

impl<'db> Deps<'db> {
    fn outer(&mut self, m: &Machine<'db>, k: Crate, file: Option<HirFileId>) -> Ref {
        // For the code of a macro, the file that calls it.
        let at = (k, file.map(|f| f.original_file(m.cx.db).file_id(m.cx.db)));
        let n = self.outer.len();
        let n = *self.outer_of.entry(at).or_insert_with(|| {
            self.outer.push(at);
            n as u32
        });
        to(CRATE, n as usize)
    }
    fn item(
        &mut self,
        m: &Machine<'db>,
        krate: Crate,
        nodes: impl FnOnce() -> Vec<(HirFileId, ErasedFileAstId)>,
    ) -> Ref {
        let nodes = nodes();
        let first = nodes.first().copied();
        let Some(first) = first.filter(|_| krate.data(m.cx.db).origin.is_local()) else {
            return self.outer(m, krate, first.map(|n| n.0));
        };
        if let Some(n) = self.item_of.get(&first) {
            return to(SIG, *n as usize);
        }
        let (file, at) = spot(m, first);
        let mut calls = vec![];
        let mut f = first.0;
        while let Some(c) = f.macro_file() {
            if reads(m, c) {
                calls.push((c, self.digest(m, c)));
            }
            f = c.loc(m.cx.db).kind.file_id();
        }
        let n = self.items.len();
        let inside =
            nodes.iter().skip(1).any(|(f, id)| f.ast_id_map(m.cx.db).get_erased(*id).kind() == SyntaxKind::BLOCK_EXPR);
        self.items.push(Item { file, at, krate, row: source::NONE, nodes, inside, calls, body_seen: false });
        self.item_of.insert(first, n as u32);
        to(SIG, n)
    }
    fn place(&mut self, m: &Machine<'db>, p: Option<Place>) -> Option<Ref> {
        let p = p?;
        Some(self.item(m, p.krate, || p.nodes))
    }
    fn def(&mut self, m: &Machine<'db>, d: &Def<'db>) -> Ref {
        let o = match d {
            Def::Fn(f) => Some((*f).into()),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => Some(*o),
            Def::Type(_) => None,
        };
        if let Some(r) = o.and_then(|o| self.body_of.get(&o)) {
            return *r;
        }
        let r = self.new_def(m, d);
        if let Some(o) = o {
            self.body_of.insert(o, r);
        }
        r
    }
    fn new_def(&mut self, m: &Machine<'db>, d: &Def<'db>) -> Ref {
        let k = m.def_crate(d);
        if !k.data(m.cx.db).origin.is_local() {
            return self.outer(m, k, m.source(d));
        }
        let p = match d {
            Def::Fn(f) => m.place((*f).into()),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => m.place(*o),
            Def::Type(a) => Some(m.type_place(*a)),
        };
        self.place(m, p).unwrap_or_else(|| self.outer(m, k, None))
    }
    fn of_trait(&mut self, m: &Machine<'db>, t: TraitId) -> Ref {
        let l = t.lookup(m.cx.db);
        self.item(m, t.krate(m.cx.db), || vec![(l.id.file_id, l.id.value.erase())])
    }
    /// Definition of a constant that is still to be computed: its value is not in the type.
    fn computed(&mut self, m: &Machine<'db>, c: SolverDefId<'db>, refs: &mut Vec<Ref>) {
        let db = m.cx.db;
        let whole = |r: Ref| if r & 7 == SIG { r | BODY } else { r };
        let of_const = |s: &mut Self, c: ConstId, refs: &mut Vec<Ref>| {
            refs.push(whole(s.def(m, &Def::Item(c.into()))));
            if let ItemContainerId::TraitId(t) = c.lookup(db).container {
                refs.push(s.of_trait(m, t));
            }
        };
        match c {
            SolverDefId::ConstId(c) => of_const(self, c, refs),
            SolverDefId::StaticId(s) => refs.push(whole(self.def(m, &Def::Item(s.into())))),
            SolverDefId::AnonConstId(a) => match a.loc(db).owner {
                ExpressionStoreOwnerId::Body(b) => {
                    let b: DefWithBodyId = b;
                    refs.push(whole(self.def(m, &Def::Item(b.into()))));
                }
                ExpressionStoreOwnerId::VariantFields(v) => {
                    let r = self.def(m, &Def::Type(v.adt_id(db)));
                    refs.push(r);
                }
                ExpressionStoreOwnerId::Signature(g) => match g {
                    GenericDefId::AdtId(a) => {
                        let r = self.def(m, &Def::Type(a));
                        refs.push(r);
                    }
                    GenericDefId::FunctionId(f) => {
                        let r = self.def(m, &Def::Fn(f));
                        refs.push(r);
                    }
                    GenericDefId::ConstId(c) => of_const(self, c, refs),
                    GenericDefId::StaticId(s) => {
                        let r = self.def(m, &Def::Item(s.into()));
                        refs.push(r);
                    }
                    GenericDefId::TraitId(t) => {
                        let r = self.of_trait(m, t);
                        refs.push(r);
                    }
                    GenericDefId::ImplId(i) => {
                        let l = i.lookup(db);
                        let r = self.item(m, i.krate(db), || vec![(l.id.file_id, l.id.value.erase())]);
                        refs.push(r);
                    }
                    GenericDefId::TypeAliasId(i) => {
                        let l = i.lookup(db);
                        let r = self.item(m, i.krate(db), || vec![(l.id.file_id, l.id.value.erase())]);
                        refs.push(r);
                    }
                },
            },
            _ => {}
        }
    }
    fn digest(&mut self, m: &Machine<'db>, c: MacroCallId) -> Option<u64> {
        *self.digests.entry(c).or_insert_with(|| digest_of(m, c))
    }
    /// True if the crates of this type are enough to judge it: nothing in it comes from the workspace.
    fn is_outside(&mut self, m: &Machine<'db>, t: Ty<'db>) -> bool {
        if let Some(o) = self.outside.get(&t) {
            return *o;
        }
        let db = m.cx.db;
        let here = match t.kind() {
            TyKind::Alias(_) => true,
            TyKind::Dynamic(b, _) => b.principal_def_id().is_some_and(|p| p.0.krate(db).data(db).origin.is_local()),
            _ => crate::reload::def_of(m, t).is_some_and(|d| m.def_crate(&d).data(db).origin.is_local()),
        };
        let mut kids = Kids::default();
        t.super_visit_with(&mut kids);
        let o = !here && kids.consts.is_empty() && kids.types.into_iter().all(|t| self.is_outside(m, t));
        self.outside.insert(t, o);
        o
    }
    fn calls_of_body(&mut self, m: &Machine<'db>, n: u32, o: InferBodyId<'db>) {
        let InferBodyId::DefWithBodyId(id) = o else { return };
        if std::mem::replace(&mut self.items[n as usize].body_seen, true) {
            return;
        }
        let (_, map) = Body::with_source_map(m.cx.db, id);
        let calls: Vec<_> =
            map.expansions().map(|(_, c)| *c).filter(|c| reads(m, *c)).map(|c| (c, self.digest(m, c))).collect();
        self.items[n as usize].calls.extend(calls);
    }
    fn ty(&mut self, t: Ty<'db>) -> Ref {
        let n = self.type_of.len();
        let pending = &mut self.pending;
        to(
            TYPE,
            *self.type_of.entry(t).or_insert_with(|| {
                pending.push(t);
                n as u32
            }) as usize,
        )
    }
    fn func(&mut self, m: &Machine<'db>, i: Inst<'db>) -> Ref {
        if let Some(n) = self.func_of.get(&i) {
            return to(FUNC, *n as usize);
        }
        let mut refs = vec![];
        let mut kids = Kids::default();
        match i {
            Inst::Fn(_, a)
            | Inst::Closure(_, a)
            | Inst::Poll(_, _, a)
            | Inst::Const(_, a)
            | Inst::Inline(_, _, _, a)
            | Inst::Derive(_, _, _, a) => a.visit_with(&mut kids),
            _ => {}
        }
        match i {
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) | Inst::Derive(_, _, t, _) => kids.types.push(t),
            Inst::CallShim { self_ty, args, ret, .. } => kids.types.extend([self_ty, args, ret]),
            _ => {}
        }
        if let Some(o) = m.owner_of(&i) {
            let r = self.def(m, &Def::Item(o));
            // A closure or an inline constant is only a number in its body.
            refs.push(if r & 7 == SIG && matches!(i, Inst::Closure(..) | Inst::Poll(..) | Inst::Inline(..)) {
                r | BODY
            } else {
                r
            });
        }
        for t in kids.types {
            refs.push(self.ty(t));
        }
        for c in kids.consts {
            self.computed(m, c, &mut refs);
        }
        refs.sort();
        refs.dedup();
        let n = self.funcs.len();
        self.funcs.push(Func { entry: m.slot(i), print: 0, refs: refs.into(), code: None });
        self.func_of.insert(i, n as u32);
        to(FUNC, n)
    }
    /// Looks at the content of the new types, and computes the missing prints.
    fn expand(&mut self, m: &Machine<'db>) {
        let db = m.cx.db;
        while let Some(t) = self.pending.pop() {
            let n = self.type_of[&t] as usize;
            let mut refs = vec![];
            if let Some(d) = crate::reload::def_of(m, t) {
                let r = self.def(m, &d);
                refs.push(if r & 7 == SIG && !matches!(d, Def::Type(_) | Def::Fn(_)) { r | BODY } else { r });
            }
            match t.kind() {
                TyKind::Dynamic(b, _) => {
                    if let Some(p) = b.principal_def_id() {
                        refs.push(self.of_trait(m, p.0));
                    }
                }
                TyKind::Alias(a) => match a.kind {
                    AliasTyKind::Opaque { def_id } => {
                        if let hir_ty::ImplTraitId::ReturnTypeImplTrait(f, _) = def_id.0.loc(db) {
                            let r = self.def(m, &Def::Fn(f));
                            refs.push(if r & 7 == SIG { r | BODY } else { r });
                        }
                    }
                    AliasTyKind::Projection { def_id } => {
                        if let ItemContainerId::TraitId(t) = def_id.0.lookup(db).container {
                            refs.push(self.of_trait(m, t));
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
            let mut kids = Kids::default();
            t.super_visit_with(&mut kids);
            for t in kids.types {
                refs.push(self.ty(t));
            }
            for c in kids.consts {
                self.computed(m, c, &mut refs);
            }
            let mut inner = vec![];
            let outside = self.is_outside(m, t);
            let (_, raw) = m.cx.rec.during(|| {
                if !outside {
                    holds(|| {
                        if let TyKind::Adt(a, args) = t.kind() {
                            let vs: Vec<VariantId> = match a.def_id() {
                                AdtId::StructId(s) => vec![s.into()],
                                AdtId::UnionId(s) => vec![s.into()],
                                AdtId::EnumId(e) => e.enum_variants(db).variants.values().map(|v| v.0.into()).collect(),
                            };
                            for v in vs {
                                for i in 0..m.cx.field_count(v) {
                                    inner.push(m.cx.field_of(v, i, args));
                                }
                            }
                        } else if matches!(t.kind(), TyKind::Coroutine(..))
                            && let Ok(f) = m.cx.future(t)
                        {
                            inner.extend(f.iter().copied());
                        }
                    });
                }
            });
            let mut fields: Vec<Ref> = inner.into_iter().map(|t| self.ty(t)).collect();
            for r in raw {
                match r {
                    Raw::Trait(t) => fields.push(self.of_trait(m, t)),
                    Raw::Hidden(f) => {
                        let r = self.def(m, &Def::Fn(f));
                        fields.push(if r & 7 == SIG { r | BODY } else { r });
                    }
                    _ => {}
                }
            }
            for v in [&mut refs, &mut fields] {
                v.sort();
                v.dedup();
            }
            if self.types.len() <= n {
                self.types.resize_with(n + 1, || Type { refs: [].into(), fields: [].into() });
            }
            self.types[n] = Type { refs: refs.into(), fields: fields.into() };
        }
        let mut p = crate::reload::prepare::Prints::new(m);
        for f in self.funcs.iter_mut().filter(|f| f.print == 0) {
            f.print = p.inst(&f.entry.inst);
        }
    }

    fn judge(
        &self,
        m: &Machine<'db>,
        new: &HashMap<FileId, Table>,
        kept: &HashSet<Crate>,
        delta: &Delta,
    ) -> Verdict<'db> {
        let db = m.cx.db;
        let far = self.look_at_options(db, delta);
        let (mut before, mut after) = (source::refs(&self.tables), source::refs(new));
        before.extend(source::refs(&far.old));
        after.extend(source::refs(&far.new));
        let flip = self.look_at_tests(db, delta, new);
        before.extend(source::refs(&flip.old));
        after.extend(source::refs(&flip.new));
        let mut diff = Diff::new(&before, &after, scope(db, &self.owners, before.keys().chain(after.keys()).copied()));
        for (k, n) in delta.names.iter().chain(&far.names) {
            diff.crates.entry(*k).or_default().insert(source::name(n));
        }
        // The procedural macros of a modified crate are no longer the same.
        let all = base_db::all_crates(db);
        let mut moved: HashSet<Crate> = new
            .keys()
            .filter(|f| {
                holds(|| {
                    db.file_source_root(**f);
                })
            })
            .flat_map(|f| relevant_crates(db, *f).iter().copied())
            .chain(delta.lost.iter().copied())
            .chain(delta.options.iter().map(|o| o.0))
            .collect();
        for k in all.iter() {
            if k.data(db).dependencies.iter().any(|d| moved.contains(&d.crate_id)) {
                moved.insert(*k);
            }
        }
        let present: HashSet<Crate> = all.iter().copied().collect();
        let keys: HashMap<FileId, HashMap<u64, u32>> = new.iter().map(|(f, t)| (*f, t.keys())).collect();
        let lost = || source::Fate { sig: true, body: true, heads: vec![] };
        let mut seen: HashMap<MacroCallId, bool> = HashMap::new();
        let items: Vec<_> = self
            .items
            .iter()
            .map(|i| {
                if flip.files.contains(&i.file) {
                    return lost();
                }
                let (Some(t), true) =
                    (self.tables.get(&i.file), present.contains(&i.krate) && !delta.lost.contains(&i.krate))
                else {
                    return if kept.contains(&i.krate) { source::Fate::default() } else { lost() };
                };
                let there = new.get(&i.file).map(|n| (n, &keys[&i.file]));
                let mut f = diff.fate(i.file, &[i.krate], t, i.row, there);
                // What a body defines goes away with it: rust-analyzer makes its blocks again, and all that they contain.
                if f.sig || f.body && i.inside {
                    return lost();
                }
                // Same number for rust-analyzer, but perhaps for another item.
                if let Some((n, _)) = there {
                    let mut same = false;
                    let ok = holds(|| {
                        same = i.nodes.iter().all(|x| {
                            let (g, at) = spot(m, *x);
                            g != i.file
                                || n.rows.get(n.at(at) as usize).is_some_and(|r| self.is_around(t, i.row, r.key))
                        }) && n.rows[n.at(spot(m, i.nodes[0]).1) as usize].key == t.rows[i.row as usize].key;
                    });
                    if !ok || !same {
                        return lost();
                    }
                }
                if delta.tests.as_ref().is_some_and(|t| t.0 == i.krate)
                    && i.calls.iter().any(|(_, h)| h.is_none_or(|h| h & 1 == 1))
                {
                    return lost();
                }
                // Many items come from the same call.
                if !i.calls.iter().all(|(c, h)| {
                    *seen.entry(*c).or_insert_with(|| {
                        let mut same = true;
                        let env = delta.env.contains(&i.krate);
                        if !env
                            && !holds(|| {
                                same = match c.loc(db).def.kind {
                                    MacroDefKind::ProcMacro(..) => !moved.contains(&c.loc(db).def.krate),
                                    _ => !placed(db, *c),
                                }
                            })
                        {
                            return false;
                        }
                        if env || !same {
                            same = false;
                            holds(|| same = h.is_some() && digest_of(m, *c) == *h);
                        }
                        same
                    })
                }) {
                    return lost();
                }
                f.sig = false;
                f
            })
            .collect();
        let crates: Vec<bool> = self
            .outer
            .iter()
            .map(|(k, f)| {
                kept.contains(k)
                    && !far.lost.contains(k)
                    && match f {
                        Some(f) => !far.files.contains(&(*k, *f)),
                        None => !far.files.iter().any(|x| x.0 == *k),
                    }
            })
            .collect();
        let good = |r: &Ref| match (r & 7, (r >> 3) as usize) {
            (SIG, n) => !items[n].sig,
            (BODY, n) => !items[n].body,
            (CRATE, n) => crates[n],
            _ => true,
        };
        // Types, then those that contain them.
        let mut types: Vec<bool> = self.types.iter().map(|t| t.refs.iter().chain(&t.fields).all(good)).collect();
        let (mut up, mut args) = (vec![vec![]; types.len()], vec![vec![]; types.len()]);
        for (n, t) in self.types.iter().enumerate() {
            for (l, to) in [(&t.refs, true), (&t.fields, false)] {
                for r in l.iter().filter(|r| **r & 7 == TYPE) {
                    up[(r >> 3) as usize].push(n as u32);
                    if to {
                        args[(r >> 3) as usize].push(n as u32);
                    }
                }
            }
        }
        let spread = |up: &Vec<Vec<u32>>, mut todo: Vec<u32>, mark: &mut dyn FnMut(u32) -> bool| {
            while let Some(n) = todo.pop() {
                for u in &up[n as usize] {
                    if mark(*u) {
                        todo.push(*u);
                    }
                }
            }
        };
        spread(&up, (0..types.len() as u32).filter(|n| !types[*n as usize]).collect(), &mut |n| {
            std::mem::replace(&mut types[n as usize], false)
        });
        // Types that have a method that changed, for the bodies that write its name.
        let mut having: HashMap<Name, HashSet<u32>> = HashMap::new();
        for h in items.iter().flat_map(|i| &i.heads) {
            having.entry(*h).or_default();
        }
        if !having.is_empty() {
            for (n, t) in self.types.iter().enumerate() {
                for r in t.refs.iter().filter(|r| **r & 7 == SIG) {
                    let i = &self.items[(r >> 3) as usize];
                    if let Some(w) = self.tables.get(&i.file).and_then(|t| t.rows.get(i.row as usize))
                        && let Some(s) = having.get_mut(&w.name)
                    {
                        s.insert(n as u32);
                    }
                }
            }
            for s in having.values_mut() {
                let todo = s.iter().copied().collect();
                spread(&args, todo, &mut |n| s.insert(n));
            }
        }
        let good = |r: &Ref| if r & 7 == TYPE { types[(r >> 3) as usize] } else { good(r) };
        let funcs: Vec<bool> = self.funcs.iter().map(|f| f.refs.iter().all(good)).collect();
        let mut codes: Vec<bool> = self
            .funcs
            .iter()
            .zip(&funcs)
            .map(|(f, ok)| {
                let Some(c) = &f.code else { return false };
                *ok && c.iter().all(|r| if matches!(r & 7, FUNC | VALUE) { funcs[(r >> 3) as usize] } else { good(r) })
                    && !c
                        .iter()
                        .filter(|r| **r & 7 == BODY)
                        .flat_map(|r| &items[(r >> 3) as usize].heads)
                        .any(|h| c.iter().any(|r| r & 7 == TYPE && having[h].contains(&(r >> 3))))
            })
            .collect();
        // Constants whose computation goes through a lost function, then the functions that contain them.
        let mut callers = vec![vec![]; funcs.len()];
        for (n, f) in self.funcs.iter().enumerate() {
            for r in f.code.iter().flatten().filter(|r| matches!(**r & 7, FUNC | VALUE)) {
                callers[(r >> 3) as usize].push(n as u32);
            }
        }
        let mut values: Vec<bool> = self.funcs.iter().zip(&codes).map(|(f, ok)| *ok || f.code.is_none()).collect();
        spread(&callers, (0..values.len() as u32).filter(|n| !values[*n as usize]).collect(), &mut |n| {
            std::mem::replace(&mut values[n as usize], false)
        });
        for (f, ok) in self.funcs.iter().zip(&mut codes) {
            *ok &= f.code.iter().flatten().all(|r| r & 7 != VALUE || values[(r >> 3) as usize]);
        }
        // Bodies all of whose uses are still right.
        let mut clean: HashSet<u32> = (0..items.len() as u32).filter(|n| !items[*n as usize].body).collect();
        for (f, ok) in self.funcs.iter().zip(&codes) {
            if !ok {
                for r in f.code.iter().flatten().filter(|r| **r & 7 == BODY) {
                    clean.remove(&(r >> 3));
                }
            }
        }
        for (t, ok) in self.types.iter().zip(&types) {
            if !ok {
                for r in t.refs.iter().filter(|r| **r & 7 == BODY) {
                    clean.remove(&(r >> 3));
                }
            }
        }
        let stats = (codes.iter().filter(|c| **c).count(), self.funcs.iter().filter(|f| f.code.is_some()).count());
        Verdict { items, crates, types, funcs, codes, values, clean, stats, _db: std::marker::PhantomData }
    }
    /// What `cfg(test)` changes in the crate that becomes a test program. All that is written in a file that speaks of it is
    /// lost; for the others, only the names count, as after a modification.
    fn look_at_tests(&self, db: &dyn hir_ty::db::HirDatabase, delta: &Delta, changed: &HashMap<FileId, Table>) -> Flip {
        let mut flip = Flip::default();
        let Some((k, a, b)) = &delta.tests else { return flip };
        let ours: Vec<_> =
            self.texts.iter().filter(|(f, _)| self.owners.get(f).is_some_and(|o| o.contains(k))).collect();
        // What macros define counts as if their expansion was written there.
        let mut more: HashMap<FileId, String> = HashMap::new();
        for (at, c) in crate_def_map(db, *k).modules().flat_map(|(_, m)| m.scope.iter_macro_invoc()) {
            if let Some(t) = about_tests(db, *c) {
                *more.entry(at.file_id.original_file(db).file_id(db)).or_default() += &t;
            }
        }
        for (f, old) in &ours {
            let more = more.get(*f);
            if more.is_none() && !changed.contains_key(*f) && !source::speaks_of_tests(old) {
                continue;
            }
            let (mut old, mut now) = (old.to_string(), old.to_string());
            holds(|| now = db.file_text(**f).text(db).to_string());
            if let Some(t) = more {
                old += t;
                now += t;
            }
            let of = |t: &str, cfg| Table::with(t, &source::Options { cfg: Some(cfg), ..Default::default() });
            flip.files.insert(**f);
            flip.old.insert(**f, of(&old, a));
            flip.new.insert(**f, of(&now, b));
        }
        flip
    }
    /// What the dependencies that are no longer compiled with the same options change.
    fn look_at_options(&self, db: &dyn hir_ty::db::HirDatabase, delta: &Delta) -> Far {
        let mut far = Far::default();
        if delta.options.is_empty() {
            return far;
        }
        for (k, a, b) in &delta.options {
            let (was, now) = (self.reached.get(k).cloned().unwrap_or_default(), reached(db, *k));
            let all: Vec<(FileId, Arc<str>)> =
                was.union(&now).map(|f| (*f, db.file_text(*f).text(db).clone())).collect();
            let mut wrappers = HashMap::new();
            for (_, t) in &all {
                if t.contains("macro_rules!") {
                    source::wrappers(t, &mut wrappers);
                }
            }
            let tables: Vec<_> = all
                .iter()
                .filter(|(f, t)| was.contains(f) != now.contains(f) || t.contains("cfg"))
                .map(|(f, t)| {
                    let of = |files: &HashSet<FileId>, cfg| {
                        if files.contains(f) {
                            Table::with(t, &source::Options { cfg: Some(cfg), wrappers: wrappers.clone() })
                        } else {
                            Table::default()
                        }
                    };
                    (*f, of(&was, a), of(&now, b))
                })
                .filter(|(_, a, b)| !a.same(b))
                .collect();
            // The same crate can be there twice, with different options: only one state of a file can be compared.
            if tables.iter().any(|t| far.old.contains_key(&t.0))
                || !source::only_adds(&tables.iter().map(|(_, a, b)| (a, b)).collect::<Vec<_>>())
            {
                far.lost.insert(*k);
                continue;
            }
            for (f, a, b) in tables {
                far.files.insert((*k, f));
                far.old.insert(f, a);
                far.new.insert(f, b);
            }
        }
        let all = base_db::all_crates(db);
        // The code of another dependency changes only if a new method takes the place of the one it called.
        let added: Vec<_> =
            Diff::new(&source::refs(&far.old), &source::refs(&far.new), source::Scope::default()).methods().collect();
        let names: HashSet<Name> = added.iter().flat_map(|(m, h, t)| [Some(*m), *h, *t]).flatten().collect();
        let mut above: HashSet<Crate> = delta.options.iter().map(|o| o.0).collect();
        for k in all.iter() {
            let macros = |k: Crate| k.data(db).target_kind.is_proc_macro();
            let d = k.data(db);
            let lost: Vec<_> =
                d.dependencies.iter().filter(|d| far.lost.contains(&d.crate_id) && !macros(d.crate_id)).collect();
            if d.origin.is_local() {
                far.names.extend(lost.iter().map(|d| (*k, d.name.to_string())));
                continue;
            }
            if !lost.is_empty() {
                far.lost.insert(*k);
                continue;
            }
            if !d.dependencies.iter().any(|d| above.contains(&d.crate_id) && !macros(d.crate_id)) {
                continue;
            }
            above.insert(*k);
            if added.is_empty() {
                continue;
            }
            for f in reached(db, *k) {
                let t = db.file_text(f).text(db);
                let here: HashSet<Name> = t
                    .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .filter(|w| !w.is_empty())
                    .map(source::name)
                    .filter(|n| names.contains(n))
                    .collect();
                if added
                    .iter()
                    .any(|(m, h, t)| here.contains(m) && [h, t].iter().all(|n| n.is_none_or(|n| here.contains(&n))))
                {
                    far.files.insert((*k, f));
                }
            }
        }
        far
    }
    /// True if `key` is that of this row or of an item around it.
    fn is_around(&self, t: &Table, row: u32, key: u64) -> bool {
        let mut n = row;
        while let Some(r) = t.rows.get(n as usize) {
            if r.key == key {
                return true;
            }
            n = r.parent;
        }
        false
    }

    /// Forgets what is lost; the rest speaks of the new sources.
    fn apply(&mut self, v: &Verdict<'db>, new: HashMap<FileId, Table>, now: Vec<(FileId, Arc<str>)>) {
        let old: HashMap<u32, u64> = self
            .items
            .iter()
            .enumerate()
            .filter_map(|(n, i)| Some((n as u32, self.tables.get(&i.file)?.rows.get(i.row as usize)?.key)))
            .collect();
        self.item_of.retain(|_, n| !v.items[*n as usize].sig);
        self.body_of.retain(|_, r| match (*r & 7, (*r >> 3) as usize) {
            (SIG, n) => !v.items[n].sig,
            (_, n) => v.crates[n],
        });
        self.type_of.retain(|_, n| v.types[*n as usize]);
        self.func_of.retain(|_, n| v.funcs[*n as usize]);
        for (f, ok) in self.funcs.iter_mut().zip(&v.codes) {
            if !ok {
                f.code = None;
            }
        }
        let changed: HashSet<FileId> = new.keys().copied().collect();
        self.tables.extend(new);
        let present: HashSet<FileId> = now.iter().map(|x| x.0).collect();
        self.texts = now.into_iter().collect();
        self.tables.retain(|f, _| present.contains(f));
        self.follow(&changed, &old);
    }
    /// Finds the items of these files again in their new table.
    fn follow(&mut self, changed: &HashSet<FileId>, old: &HashMap<u32, u64>) {
        let keys: HashMap<FileId, HashMap<u64, u32>> =
            changed.iter().filter_map(|f| Some((*f, self.tables.get(f)?.keys()))).collect();
        for (n, i) in self.items.iter_mut().enumerate().filter(|(_, i)| changed.contains(&i.file)) {
            i.row = old.get(&(n as u32)).and_then(|k| keys.get(&i.file)?.get(k)).copied().unwrap_or(0);
            // Its body will be looked at again if it is translated again.
            i.body_seen = false;
        }
    }
}
impl<'db> Verdict<'db> {
    pub fn entry(&self, m: &Machine<'db>, i: &Inst<'db>) -> bool {
        m.deps.borrow().func_of.get(i).is_some_and(|n| self.funcs[*n as usize])
    }
    pub fn code(&self, m: &Machine<'db>, i: &Inst<'db>) -> bool {
        m.deps.borrow().func_of.get(i).is_some_and(|n| self.codes[*n as usize])
    }
    pub fn value(&self, m: &Machine<'db>, i: &Inst<'db>) -> bool {
        m.deps.borrow().func_of.get(i).is_some_and(|n| self.codes[*n as usize] && self.values[*n as usize])
    }
    /// The body itself, and all that was made of it.
    pub fn body(&self, m: &Machine<'db>, o: InferBodyId<'db>) -> bool {
        m.deps.borrow().body_of.get(&o).is_some_and(|r| match (r & 7, r >> 3) {
            (SIG, n) => self.clean.contains(&n),
            (_, n) => self.crates[n as usize],
        })
    }
    /// What its number designates.
    pub fn owner(&self, m: &Machine<'db>, o: InferBodyId<'db>) -> bool {
        m.deps.borrow().body_of.get(&o).is_some_and(|r| match (r & 7, (r >> 3) as usize) {
            (SIG, n) => !self.items[n].body,
            (_, n) => self.crates[n],
        })
    }
    pub fn ty(&self, m: &Machine<'db>, t: Ty<'db>) -> bool {
        m.deps.borrow().type_of.get(&t).is_some_and(|n| self.types[*n as usize])
    }
}
/// What `cfg(test)` changes in a crate.
#[derive(Default)]
struct Flip {
    /// Files where nothing is kept.
    files: HashSet<FileId>,
    old: HashMap<FileId, Table>,
    new: HashMap<FileId, Table>,
}
/// What changed in the dependencies whose sources are the same.
#[derive(Default)]
struct Far {
    /// Their files that differ, and those that these differences reach.
    files: HashSet<(Crate, FileId)>,
    old: HashMap<FileId, Table>,
    new: HashMap<FileId, Table>,
    /// Crates to translate again entirely.
    lost: HashSet<Crate>,
    /// Their names, for the crates of the workspace that use them.
    names: Vec<(Crate, String)>,
}
/// Files of this crate that a `mod` leads to.
fn reached(db: &dyn hir_ty::db::HirDatabase, k: Crate) -> HashSet<FileId> {
    crate_def_map(db, k).modules().filter_map(|(_, m)| m.origin.file_id()).map(|f| f.file_id(db)).collect()
}
/// Crates that contain each of these files.
fn owners(db: &dyn hir_ty::db::HirDatabase, files: impl Iterator<Item = FileId>) -> HashMap<FileId, Vec<Crate>> {
    files
        .filter_map(|f| {
            let mut of = vec![];
            holds(|| of.extend(relevant_crates(db, f).iter().copied()));
            (!of.is_empty()).then_some((f, of))
        })
        .collect()
}
/// Which file can name what others define. `before`: the crates of the files in the old version.
fn scope(
    db: &dyn hir_ty::db::HirDatabase,
    before: &HashMap<FileId, Vec<Crate>>,
    files: impl Iterator<Item = FileId>,
) -> source::Scope {
    let all = base_db::all_crates(db);
    let number: HashMap<Crate, u32> = all.iter().enumerate().map(|(n, k)| (*k, n as u32)).collect();
    // The dependencies come before the crates that use them.
    let mut uses: Vec<HashSet<u32>> = vec![];
    for (n, k) in all.iter().enumerate() {
        let mut mine = HashSet::from([n as u32]);
        for d in &k.data(db).dependencies {
            mine.extend(&uses[number[&d.crate_id] as usize]);
        }
        uses.push(mine);
    }
    let mut now = owners(db, files);
    for (f, k) in before {
        now.entry(*f).or_default().extend(k);
    }
    source::Scope {
        crates: now.into_iter().map(|(f, k)| (f, k.iter().filter_map(|k| number.get(k).copied()).collect())).collect(),
        uses,
    }
}
/// File and offset of an item, outside macros.
fn spot(m: &Machine<'_>, (f, id): (HirFileId, ErasedFileAstId)) -> (FileId, u32) {
    let db = m.cx.db;
    match f.macro_file() {
        Some(c) => {
            let r = c.loc(db).kind.original_call_range_with_input(db);
            (r.file_id.file_id(db), r.range.start().into())
        }
        None => (f.original_file(db).file_id(db), f.ast_id_map(db).get_erased(id).text_range().start().into()),
    }
}
