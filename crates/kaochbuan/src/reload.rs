//! Hot reload: applies modified files to a running machine.
//!
//! rust-analyzer updates its database, then the IL of the workspace bodies already translated is compared. Only those
//! that differ change: their slot of the table is emptied, and the next call takes the new code.
pub mod check;
pub mod depend;
pub mod prepare;
pub mod source;

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, HashMap, HashSet},
    ops::ControlFlow,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::{
        Once,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    time::{Duration, Instant},
};

use base_db::{SourceDatabase, SourceRoot};
use hir_def::{
    AdtId, CallableDefId, DefWithBodyId, ExpressionStoreOwnerId, FunctionId, GenericDefId, HasModule, ItemContainerId,
    Lookup, ModuleId, expr_store,
    nameres::crate_def_map,
    signatures::{FunctionSignature, StaticSignature},
};
use hir_expand::{HirFileId, MacroCallKind};
use hir_ty::{
    InferBodyId, InferenceResult,
    db::InternedCoroutineId,
    next_solver::{Const, ConstKind, DbInterner, SolverDefId, Ty, TyKind},
};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use rustc_type_ir::{TypeSuperVisitable, TypeVisitable, TypeVisitor, inherent::IntoKind};
use syntax::{
    AstNode, Edition, SourceFile, SyntaxNode, WalkEvent,
    ast::{self, HasName},
};

use crate::{
    codegen::bytecode::{Code, Entry, Op},
    il::{Body, Callee, Inst, Term},
    runtime::{
        machine::{Key, Machine},
        sync::Table,
    },
};

/// Modification of a source file.
pub struct Edit {
    pub file: vfs::FileId,
    /// `None`: the file no longer exists.
    pub text: Option<String>,
    /// For a file that rust-analyzer does not know yet: its path, and a file of the same package.
    pub new: Option<(vfs::VfsPath, vfs::FileId)>,
}

/// Effect of a reload.
#[derive(Debug, Default)]
pub struct Report {
    /// Replaced bodies.
    pub changed: Vec<String>,
    /// Bodies that can no longer be translated: calling them panics with this message.
    pub broken: Vec<(String, String)>,
    pub warnings: Vec<String>,
    /// Reason to restart. The sources are up to date, but the code may be only partly replaced: the program must not go on.
    pub restart: Option<String>,
    /// The initial value of a static in use changed: this program keeps the old one.
    pub statics: bool,
    /// Functions that no longer exist.
    pub gone: Vec<FunctionId>,
    /// Only files that no `mod` references changed.
    pub idle: bool,
    /// All the code of the workspace has to be translated again, not only the modified bodies.
    pub wide: bool,
    /// Update of the sources, comparison, translation.
    pub times: [Duration; 3],
}

/// What decides the reach of a change: the types on one side, the rest outside the bodies on the other.
#[derive(PartialEq, Default)]
struct Shape {
    types: BTreeMap<String, String>,
    rest: String,
}

fn tokens(n: &SyntaxNode, skip: &dyn Fn(&SyntaxNode) -> bool, out: &mut String) {
    let mut walk = n.preorder_with_tokens();
    while let Some(e) = walk.next() {
        match e {
            WalkEvent::Enter(syntax::NodeOrToken::Node(c)) if &c != n && skip(&c) => walk.skip_subtree(),
            WalkEvent::Enter(syntax::NodeOrToken::Token(t)) if !t.kind().is_trivia() => {
                out.push_str(t.text());
                out.push(' ');
            }
            _ => {}
        }
    }
}
fn is_type(n: &SyntaxNode) -> bool {
    ast::Struct::can_cast(n.kind()) || ast::Enum::can_cast(n.kind()) || ast::Union::can_cast(n.kind())
}
fn shape(text: &str) -> Shape {
    let tree = SourceFile::parse(text, Edition::CURRENT).tree();
    let mut s = Shape::default();
    for n in tree.syntax().descendants().filter(is_type) {
        // Path: the names of the enclosing items.
        let name =
            |n: &SyntaxNode| ast::AnyHasName::cast(n.clone()).and_then(|n| n.name()).map(|n| n.text().to_string());
        let path: Vec<String> = n.ancestors().filter_map(|a| name(&a)).collect();
        let mut t = String::new();
        tokens(&n, &|_| false, &mut t);
        s.types.entry(path.into_iter().rev().collect::<Vec<_>>().join("::")).or_default().push_str(&t);
    }
    // A free or inherent function does not count: its callers change by themselves along with it.
    let free = |n: &SyntaxNode| {
        ast::Fn::can_cast(n.kind())
            && !n
                .ancestors()
                .skip(1)
                .any(|a| ast::Trait::can_cast(a.kind()) || ast::Impl::cast(a).is_some_and(|i| i.trait_().is_some()))
    };
    let skip = |n: &SyntaxNode| {
        is_type(n)
            || free(n)
            || ast::BlockExpr::can_cast(n.kind()) && n.parent().is_some_and(|p| ast::Fn::can_cast(p.kind()))
            || ast::Expr::can_cast(n.kind()) && n.parent().is_some_and(|p| ast::Static::can_cast(p.kind()))
    };
    tokens(tree.syntax(), &skip, &mut s.rest);
    // Implementations and constants placed inside the bodies.
    for n in tree.syntax().descendants().filter(|n| {
        (ast::Impl::can_cast(n.kind()) || ast::Const::can_cast(n.kind()))
            && n.ancestors().skip(1).any(|a| ast::BlockExpr::can_cast(a.kind()))
    }) {
        tokens(&n, &skip, &mut s.rest);
    }
    s
}
/// First syntax error: (line, message).
pub fn syntax_error(text: &str) -> Option<(usize, String)> {
    let p = SourceFile::parse(text, Edition::CURRENT);
    let e = p.errors().into_iter().next()?;
    Some((text[..usize::from(e.range().start())].bytes().filter(|b| *b == b'\n').count() + 1, e.to_string()))
}

/// What a type or an instance can mention.
pub enum Def<'db> {
    Fn(FunctionId),
    Closure(InferBodyId<'db>),
    /// Future of an `async` body, and its type.
    Future(InferBodyId<'db>, Ty<'db>),
    Item(InferBodyId<'db>),
    Type(AdtId),
}
pub(crate) fn def_of<'db>(m: &Machine<'db>, t: Ty<'db>) -> Option<Def<'db>> {
    let db = m.cx.db;
    Some(match t.kind() {
        TyKind::Adt(a, _) => Def::Type(a.def_id()),
        TyKind::FnDef(d, _) => match d.0 {
            CallableDefId::FunctionId(f) => Def::Fn(f),
            CallableDefId::StructId(s) => Def::Type(s.into()),
            CallableDefId::EnumVariantId(v) => Def::Type(v.lookup(db).parent.into()),
        },
        TyKind::Closure(c, _) => Def::Closure(c.0.loc(db).owner),
        TyKind::CoroutineClosure(c, _) => Def::Closure(c.0.loc(db).owner),
        TyKind::Coroutine(c, _) => Def::Future(c.0.loc(db).owner, t),
        _ => return None,
    })
}
struct Find<'a, 'db> {
    m: &'a Machine<'db>,
    hit: &'a dyn Fn(Def<'db>) -> bool,
}
impl<'db> TypeVisitor<DbInterner<'db>> for Find<'_, 'db> {
    type Result = ControlFlow<()>;
    fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
        let hit = def_of(self.m, t).is_some_and(self.hit);
        if hit { ControlFlow::Break(()) } else { t.super_visit_with(self) }
    }
    fn visit_const(&mut self, c: Const<'db>) -> ControlFlow<()> {
        if computed_in(self.m, c).is_some_and(self.hit) { ControlFlow::Break(()) } else { c.super_visit_with(self) }
    }
}
/// Where a constant that is still to be computed is written, such as the length of `[u8; <T as Trait>::SIZE]`: nothing else in
/// the type tells that it depends on the sources. Like a closure, it is only a number in a body.
fn computed_in<'db>(m: &Machine<'db>, c: Const<'db>) -> Option<Def<'db>> {
    let db = m.cx.db;
    let ConstKind::Unevaluated(u) = c.kind() else { return None };
    Some(match u.kind.def_id() {
        SolverDefId::ConstId(c) => Def::Item(c.into()),
        SolverDefId::StaticId(s) => Def::Item(s.into()),
        SolverDefId::AnonConstId(a) => match a.loc(db).owner {
            ExpressionStoreOwnerId::Body(b) => {
                let b: DefWithBodyId = b;
                Def::Closure(b.into())
            }
            ExpressionStoreOwnerId::VariantFields(v) => Def::Type(v.adt_id(db)),
            ExpressionStoreOwnerId::Signature(GenericDefId::AdtId(a)) => Def::Type(a),
            ExpressionStoreOwnerId::Signature(GenericDefId::FunctionId(f)) => Def::Fn(f),
            ExpressionStoreOwnerId::Signature(_) => Def::Item(a.into()),
        },
        _ => return None,
    })
}
/// Where a body is defined: its module, and the syntax items around it, itself included.
pub(crate) struct Place {
    pub(crate) krate: base_db::Crate,
    module: ModuleId,
    pub(crate) nodes: Vec<(HirFileId, span::ErasedFileAstId)>,
}

/// Bodies and types of the workspace that the machine mentions, and what was already traversed to find them: from one
/// reload to the next, only what is new is examined.
#[derive(Default)]
struct Known<'db> {
    bodies: HashMap<InferBodyId<'db>, Place>,
    types: HashMap<AdtId, Place>,
    seen: HashSet<InferBodyId<'db>>,
    seen_adts: HashSet<AdtId>,
    seen_types: HashSet<Ty<'db>>,
    seen_insts: HashSet<Inst<'db>>,
}
/// What the reloads leave for the next ones, and for the running code.
#[derive(Default)]
pub struct Changes<'db> {
    /// Number of reloads and cleanups: each thread then clears its solver cache.
    version: Cell<u32>,
    /// Changes when a virtual method may have a new target.
    epoch: Cell<u64>,
    known: Table<Known<'db>>,
    /// Bodies kept from another version of the project: rust-analyzer has not looked at them again yet.
    unseen: Cell<bool>,
}
impl Changes<'_> {
    pub fn version(&self) -> u32 {
        self.version.get()
    }
    /// Address of the number that changes with the virtual methods, read directly by the machine code.
    pub fn epoch(&self) -> usize {
        self.epoch.as_ptr() as usize
    }
}
/// Traverses the types only once each.
struct Note<'a, 'db> {
    m: &'a Machine<'db>,
    k: &'a mut Known<'db>,
}
impl<'db> Note<'_, 'db> {
    fn note(&mut self, d: Def<'db>) {
        let m = self.m;
        let o = match d {
            Def::Fn(f) => f.into(),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => o,
            Def::Type(a) => {
                if self.k.seen_adts.insert(a) && m.in_workspace(Def::Type(a)) {
                    let p = m.type_place(a);
                    self.k.types.insert(a, p);
                }
                return;
            }
        };
        if self.k.seen.insert(o)
            && m.is_local(owner_crate(m, o))
            && let Some(p) = m.place(o)
        {
            self.k.bodies.insert(o, p);
        }
    }
    fn inst(&mut self, i: &Inst<'db>) {
        if !self.k.seen_insts.insert(*i) {
            return;
        }
        match *i {
            Inst::Fn(f, a) => {
                self.note(Def::Fn(f));
                let _ = a.visit_with(self);
            }
            Inst::Closure(c, a) => {
                self.note(Def::Closure(c.loc(self.m.cx.db).owner));
                let _ = a.visit_with(self);
            }
            Inst::Poll(c, _, a) => {
                self.note(Def::Closure(c.loc(self.m.cx.db).owner));
                let _ = a.visit_with(self);
            }
            Inst::Const(c, a) => {
                self.note(Def::Item(c.into()));
                let _ = a.visit_with(self);
            }
            Inst::Static(s) => self.note(Def::Item(s.into())),
            Inst::Inline(o, _, _, a) => {
                self.note(Def::Closure(o));
                let _ = a.visit_with(self);
            }
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) => {
                let _ = self.visit_ty(t);
            }
            Inst::CallShim { self_ty, args, ret, .. } => {
                for t in [self_ty, args, ret] {
                    let _ = self.visit_ty(t);
                }
            }
            Inst::Derive(_, _, t, a) => {
                let _ = self.visit_ty(t);
                let _ = a.visit_with(self);
            }
            Inst::StartPanic => {}
        }
    }
}
impl<'db> TypeVisitor<DbInterner<'db>> for Note<'_, 'db> {
    type Result = ControlFlow<()>;
    fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
        if !self.k.seen_types.insert(t) {
            return ControlFlow::Continue(());
        }
        if let Some(d) = def_of(self.m, t) {
            self.note(d);
        }
        t.super_visit_with(self)
    }
}

thread_local!(static QUIET: Cell<bool> = const { Cell::new(false) });
/// Runs `f`, false if it panics, without printing anything.
pub(crate) fn holds(f: impl FnOnce()) -> bool {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let old = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |i| {
            if !QUIET.get() {
                old(i);
            }
        }));
    });
    QUIET.set(true);
    let r = catch_unwind(AssertUnwindSafe(f)).is_ok();
    QUIET.set(false);
    r
}
/// Has rust-analyzer verify these bodies again on several threads. When the list of items of a crate
/// changes, it analyzes all its bodies again: this is most of the delay. The results stay in the shared database.
fn analyze(db: &RootDatabase, bodies: Vec<InferBodyId<'_>>) {
    struct Share<T>(T);
    // Identifiers, and one handle on the database per thread: rust-analyzer is designed for this.
    unsafe impl<T> Send for Share<T> {}
    unsafe impl<T> Sync for Share<T> {}
    let (bodies, next) = (Share(bodies), AtomicUsize::new(0));
    let n = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8).min(bodies.0.len() / 16);
    std::thread::scope(|s| {
        for _ in 0..n {
            let (db, bodies, next) = (Share(db.clone()), &bodies, &next);
            std::thread::Builder::new()
                .name("analyze".into())
                .stack_size(256 << 20)
                .spawn_scoped(s, move || {
                    let db = db;
                    let db = &db.0;
                    hir_ty::attach_db(db, || {
                        while let Some(o) = bodies.0.get(next.fetch_add(1, Relaxed)) {
                            // The lifetime of an identifier is that of the database, which all the handles share.
                            let o: InferBodyId<'_> = unsafe { std::mem::transmute(*o) };
                            expr_store::ExpressionStore::of(db, o.expression_store_owner(db));
                            InferenceResult::of(db, o);
                        }
                    });
                })
                .expect("analysis thread");
        }
    });
}
fn owner_crate(m: &Machine<'_>, o: InferBodyId<'_>) -> base_db::Crate {
    o.expression_store_owner(m.cx.db).krate(m.cx.db)
}

/// What a modification of the sources changes in the bodies already translated.
#[derive(Default)]
struct Diff<'db> {
    /// Bodies that no longer exist.
    gone: HashSet<InferBodyId<'db>>,
    /// Bodies computed again by rust-analyzer.
    touched: HashSet<InferBodyId<'db>>,
    /// Among them, those whose IL differs.
    changed: HashSet<InferBodyId<'db>>,
    /// Among them, functions whose parameters or result have another type.
    resigned: HashSet<FunctionId>,
    /// Futures whose layout is no longer the same.
    dead: HashSet<Ty<'db>>,
}
impl<'db> Diff<'db> {
    /// The numbers of the closures and futures of a modified body no longer have the same meaning.
    fn replaced(&self, d: &Def<'db>) -> bool {
        match d {
            Def::Closure(o) | Def::Future(o, _) => self.changed.contains(o) || self.gone.contains(o),
            Def::Fn(f) => self.resigned.contains(f) || self.gone.contains(&InferBodyId::from(*f)),
            Def::Item(o) => self.gone.contains(o),
            Def::Type(_) => false,
        }
    }
}

impl<'db> Machine<'db> {
    fn is_local(&self, k: base_db::Crate) -> bool {
        k.data(self.cx.db).origin.is_local()
    }
    pub(crate) fn mentions(&self, t: impl TypeVisitable<DbInterner<'db>>, hit: &dyn Fn(Def<'db>) -> bool) -> bool {
        t.visit_with(&mut Find { m: self, hit }).is_break()
    }
    fn inst_mentions(&self, i: &Inst<'db>, hit: &dyn Fn(Def<'db>) -> bool) -> bool {
        match *i {
            Inst::Fn(f, a) => hit(Def::Fn(f)) || self.mentions(a, hit),
            Inst::Closure(c, a) => hit(Def::Closure(c.loc(self.cx.db).owner)) || self.mentions(a, hit),
            Inst::Poll(c, _, a) => hit(Def::Closure(c.loc(self.cx.db).owner)) || self.mentions(a, hit),
            Inst::Const(c, a) => hit(Def::Item(c.into())) || self.mentions(a, hit),
            Inst::Static(s) => hit(Def::Item(s.into())),
            Inst::Inline(o, _, _, a) => hit(Def::Closure(o)) || self.mentions(a, hit),
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) => self.mentions(t, hit),
            Inst::CallShim { self_ty, args, ret, .. } => {
                self.mentions(self_ty, hit) || self.mentions(args, hit) || self.mentions(ret, hit)
            }
            Inst::Derive(_, _, t, a) => self.mentions(t, hit) || self.mentions(a, hit),
            Inst::StartPanic => false,
        }
    }
    fn in_workspace(&self, d: Def<'db>) -> bool {
        self.is_local(self.def_crate(&d))
    }
    pub(crate) fn def_crate(&self, d: &Def<'db>) -> base_db::Crate {
        match d {
            Def::Fn(f) => f.krate(self.cx.db),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => owner_crate(self, *o),
            Def::Type(a) => a.module(self.cx.db).krate(self.cx.db),
        }
    }
    /// The file that defines it, possibly made by a macro. Reads nothing that depends on the content of the sources.
    pub(crate) fn source(&self, d: &Def<'db>) -> Option<HirFileId> {
        let db = self.cx.db;
        let o = match d {
            Def::Fn(f) => return Some(f.lookup(db).id.file_id),
            Def::Type(AdtId::StructId(s)) => return Some(s.lookup(db).id.file_id),
            Def::Type(AdtId::EnumId(s)) => return Some(s.lookup(db).id.file_id),
            Def::Type(AdtId::UnionId(s)) => return Some(s.lookup(db).id.file_id),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => *o,
        };
        let d = match o {
            InferBodyId::DefWithBodyId(d) => d,
            InferBodyId::AnonConstId(a) => match a.loc(db).owner {
                ExpressionStoreOwnerId::Body(d) => d,
                _ => return None,
            },
        };
        Some(match d {
            DefWithBodyId::FunctionId(f) => f.lookup(db).id.file_id,
            DefWithBodyId::ConstId(c) => c.lookup(db).id.file_id,
            DefWithBodyId::StaticId(s) => s.lookup(db).id.file_id,
            DefWithBodyId::VariantId(v) => v.lookup(db).id.file_id,
        })
    }
    /// True for the code that the user can modify: it must not be copied into its callers.
    pub fn editable(&self, i: &Inst<'db>) -> bool {
        self.live && matches!(*i, Inst::Fn(f, _) if self.is_local(f.krate(self.cx.db)))
    }

    pub(crate) fn owner(&self, k: &Key<'db>) -> InferBodyId<'db> {
        match *k {
            Key::Item(o) | Key::Inline(o, ..) => o,
            Key::Closure(c) => c.loc(self.cx.db).owner,
        }
    }
    /// Addresses of rust-analyzer's results for this body: they move only if it computed it again.
    fn stamp(&self, o: InferBodyId<'db>) -> (usize, usize) {
        let db = self.cx.db;
        (
            expr_store::ExpressionStore::of(db, o.expression_store_owner(db)) as *const _ as usize,
            InferenceResult::of(db, o) as *const _ as usize,
        )
    }
    fn stamps(&self) -> HashMap<InferBodyId<'db>, (usize, usize)> {
        let owners: HashSet<_> = self
            .bodies
            .borrow()
            .keys()
            .map(|k| self.owner(k))
            .chain(self.cx.coroutines.borrow().keys().map(|k| k.0.loc(self.cx.db).owner))
            .collect();
        owners.into_iter().filter(|o| self.is_local(owner_crate(self, *o))).map(|o| (o, self.stamp(o))).collect()
    }

    pub(crate) fn place(&self, o: InferBodyId<'db>) -> Option<Place> {
        let db = self.cx.db;
        let mut nodes = vec![];
        let def = match o {
            InferBodyId::DefWithBodyId(d) => d,
            InferBodyId::AnonConstId(a) => match a.loc(db).owner {
                ExpressionStoreOwnerId::Body(d) => d,
                _ => return None,
            },
        };
        let container = match def {
            DefWithBodyId::FunctionId(f) => {
                let l = f.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                l.container
            }
            DefWithBodyId::ConstId(c) => {
                let l = c.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                l.container
            }
            DefWithBodyId::StaticId(s) => {
                let l = s.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                l.container
            }
            DefWithBodyId::VariantId(v) => {
                let l = v.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                ItemContainerId::ModuleId(l.parent.lookup(db).container)
            }
        };
        let module = match container {
            ItemContainerId::ModuleId(m) => m,
            ItemContainerId::ImplId(i) => {
                let l = i.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                l.container
            }
            ItemContainerId::TraitId(t) => {
                let l = t.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                l.container
            }
            ItemContainerId::ExternBlockId(e) => {
                let l = e.lookup(db);
                nodes.push((l.id.file_id, l.id.value.erase()));
                l.container
            }
        };
        Some(self.around(module, nodes))
    }
    pub(crate) fn type_place(&self, a: AdtId) -> Place {
        let db = self.cx.db;
        let (m, n) = match a {
            AdtId::StructId(s) => {
                let l = s.lookup(db);
                (l.container, (l.id.file_id, l.id.value.erase()))
            }
            AdtId::EnumId(s) => {
                let l = s.lookup(db);
                (l.container, (l.id.file_id, l.id.value.erase()))
            }
            AdtId::UnionId(s) => {
                let l = s.lookup(db);
                (l.container, (l.id.file_id, l.id.value.erase()))
            }
        };
        self.around(m, vec![n])
    }
    fn around(&self, mut module: ModuleId, mut nodes: Vec<(HirFileId, span::ErasedFileAstId)>) -> Place {
        let db = self.cx.db;
        // An item defined in a body also depends on the block that contains it.
        while let Some(b) = module.block(db) {
            let a = b.ast_id(db);
            nodes.push((a.file_id, a.value.erase()));
            module = unsafe { b.module(db).to_static() };
        }
        Place { krate: module.krate(db), module, nodes }
    }
    /// Collects what the machine mentions since the last time.
    fn survey(&self) {
        let mut k = self.changes.known.borrow_mut();
        let mut n = Note { m: self, k: &mut k };
        for i in self.entries.borrow().keys() {
            n.inst(i);
        }
        self.constants.each(|i| n.inst(i));
        for t in self.vtables.borrow().keys() {
            let _ = n.visit_ty(*t);
        }
        for t in self.type_ids.borrow().keys() {
            let _ = n.visit_ty(*t);
        }
        for t in self.cx.layouts.borrow().keys() {
            let _ = n.visit_ty(*t);
        }
        for b in self.bodies.borrow().keys() {
            n.note(Def::Item(self.owner(b)));
        }
        for c in self.cx.coroutines.borrow().keys() {
            n.note(Def::Item(c.0.loc(self.cx.db).owner));
        }
        self.locations.each_function(|f| n.note(Def::Fn(f)));
        self.locations.each_owner(|o| n.note(Def::Item(o)));
    }
    fn file_exists(&self, f: HirFileId) -> bool {
        let Some(m) = f.macro_file() else { return true };
        match &m.loc(self.cx.db).kind {
            MacroCallKind::FnLike { ast_id, .. } => self.node_exists(ast_id.file_id, ast_id.value.erase()),
            MacroCallKind::Derive { ast_id, .. } => self.node_exists(ast_id.file_id, ast_id.value.erase()),
            MacroCallKind::Attr { ast_id, .. } => self.node_exists(ast_id.file_id, ast_id.value.erase()),
        }
    }
    fn node_exists(&self, f: HirFileId, id: span::ErasedFileAstId) -> bool {
        if !self.file_exists(f) {
            return false;
        }
        let map = f.ast_id_map(self.cx.db);
        // Only way to ask the question: this lookup panics if the item is absent.
        holds(|| {
            map.get_erased(id);
        })
    }
    /// True if a `mod` leads to this file.
    fn is_module(&self, f: vfs::FileId) -> bool {
        let db = self.cx.db;
        base_db::relevant_crates(db, f).iter().any(|k| crate_def_map(db, *k).modules_for_file(db, f).next().is_some())
    }

    /// Applies these modifications. `None`: to be tried again, a translation is in progress.
    ///
    /// # Safety
    /// `db` must be the database of this machine, without any other handle; no other code may use it
    /// outside the machine.
    pub unsafe fn reload(&self, db: *mut RootDatabase, files: &[Edit]) -> Option<Report> {
        self.alone(|| unsafe { self.reload_alone(db, files) })
    }
    /// Translates, while the old source is still known, the code that the futures of these files have not reached
    /// yet: their end or their drop will need it after the reload.
    fn settle(&self, files: &[Edit]) {
        const MOST: usize = 4000;
        let mut tried: HashSet<Inst<'db>> = HashSet::new();
        let mut edited: HashMap<InferBodyId<'db>, bool> = HashMap::new();
        let mut future: HashSet<Ty<'db>> = HashSet::new();
        while tried.len() < MOST {
            let known: Vec<_> = self.cx.futures.borrow().iter().map(|(t, f)| (*t, f.clone())).collect();
            for (t, _) in &known {
                let Some(Def::Future(o, _)) = def_of(self, *t) else { continue };
                let here = *edited.entry(o).or_insert_with(|| {
                    self.place(o).is_some_and(|p| {
                        p.nodes.iter().any(|(f, _)| {
                            let f = f.original_file(self.cx.db).file_id(self.cx.db);
                            files.iter().any(|e| e.file == f)
                        })
                    })
                });
                if here {
                    future.insert(*t);
                }
            }
            if future.is_empty() {
                return;
            }
            loop {
                let hit = |d: Def<'db>| matches!(d, Def::Future(_, t) if future.contains(&t));
                let more: Vec<_> = known
                    .iter()
                    .filter(|(t, f)| {
                        !future.contains(t) && (self.mentions(*t, &hit) || f.iter().any(|f| self.mentions(*f, &hit)))
                    })
                    .map(|p| p.0)
                    .collect();
                if more.is_empty() {
                    break;
                }
                future.extend(more);
            }
            let hit = |d: Def<'db>| matches!(d, Def::Future(_, t) if future.contains(&t));
            let polls: HashSet<_> = future.iter().filter_map(|t| crate::il::coroutine::of(*t)).collect();
            let waiting: Vec<_> = self
                .entries
                .borrow()
                .iter()
                .filter(|(i, e)| e.code().is_none() && !tried.contains(*i))
                .map(|(i, e)| (*i, *e))
                .collect();
            let todo: Vec<_> = waiting
                .into_iter()
                .filter(|(i, _)| {
                    self.inst_mentions(i, &hit)
                        || match *i {
                            Inst::Poll(c, m, a) => polls.contains(&(c, m, a)),
                            Inst::Fn(f, a) => self.returns_opaque(f) && self.mentions(self.output(f, a), &hit),
                            _ => false,
                        }
                })
                .collect();
            if todo.is_empty() {
                return;
            }
            // An error only concerns the code that would reach it.
            for (i, e) in todo {
                tried.insert(i);
                let _ = self.code(e);
            }
        }
    }
    fn output(&self, f: FunctionId, a: hir_ty::next_solver::GenericArgs<'db>) -> Ty<'db> {
        self.cx.norm(
            self.cx
                .db
                .callable_item_signature(CallableDefId::FunctionId(f))
                .instantiate(self.cx.it(), a)
                .skip_norm_wip()
                .skip_binder()
                .output(),
        )
    }
    /// Gives back to the system the memory of the analysis that is no longer used. rust-analyzer only forgets its surplus
    /// results at the next modification: one is simulated for it. False if a translation is in progress: to be tried again.
    ///
    /// # Safety
    /// Like `reload`.
    pub unsafe fn tidy(&self, db: *mut RootDatabase) -> bool {
        let done = self
            .alone(|| unsafe {
                salsa::Database::synthetic_write(&mut *db, salsa::Durability::LOW);
                self.changes.version.set(self.changes.version.get() + 1);
                self.cx.refresh();
            })
            .is_some();
        if done {
            crate::runtime::memory::trim();
        }
        done
    }
    /// Gives these sources to rust-analyzer, without looking at what they change: `switch` must follow. No program must be
    /// running.
    ///
    /// # Safety
    /// Like `reload`.
    pub unsafe fn apply(&self, db: *mut RootDatabase, files: &[Edit]) {
        let mut change = ChangeWithProcMacros::default();
        for Edit { file: f, text, new } in files {
            if new.is_some() || text.is_none() {
                unsafe {
                    self.set_root(db, *f, new.as_ref());
                }
            }
            change.change_file(
                *f,
                text.as_ref().map(|t| crate::front::project::fix(self.cx.db, *f, t).unwrap_or_else(|| t.clone())),
            );
        }
        unsafe {
            (*db).apply_change(change);
        }
        self.changes.version.set(self.changes.version.get() + 1);
        self.cx.refresh();
    }
    /// Has rust-analyzer look at the bodies kept by `switch`: the comparison starts from its results.
    fn look_again(&self, db: *mut RootDatabase) {
        if !self.changes.unseen.replace(false) {
            return;
        }
        let local = |o: &InferBodyId<'db>| self.is_local(owner_crate(self, *o));
        let keys: HashSet<Key<'db>> = self
            .entries
            .borrow()
            .values()
            .filter(|e| e.code().is_some())
            .filter_map(|e| {
                Some(match e.inst {
                    Inst::Fn(f, _) => Key::Item(f.into()),
                    Inst::Closure(c, _) => Key::Closure(c),
                    Inst::Const(c, _) => Key::Item(c.into()),
                    Inst::Static(s) => Key::Item(s.into()),
                    Inst::Inline(o, x, r, _) => Key::Inline(o, x, r),
                    _ => return None,
                })
            })
            .filter(|k| local(&self.owner(k)))
            .collect();
        let owners: HashSet<_> = keys
            .iter()
            .map(|k| self.owner(k))
            .chain(self.bodies.borrow().keys().map(|k| self.owner(k)))
            .chain(self.cx.coroutines.borrow().keys().map(|k| k.0.loc(self.cx.db).owner))
            .filter(local)
            .collect();
        // The blocks and their modules come from the bodies, which must therefore come first.
        unsafe {
            analyze(&*db, owners.into_iter().collect());
        }
        for k in keys {
            self.body(k);
        }
    }
    unsafe fn reload_alone(&self, db: *mut RootDatabase, files: &[Edit]) -> Report {
        self.tiers.reloading();
        let mut r = Report::default();
        let start = Instant::now();
        self.look_again(db);
        self.settle(files);
        let before = self.stamps();
        self.survey();
        let moved = unsafe { self.write_files(db, files, &mut r) };
        r.times[0] = start.elapsed();
        if r.restart.is_some() {
            return r;
        }
        self.look_at_modules(moved, files, &mut r);
        self.changes.version.set(self.changes.version.get() + 1);
        self.cx.refresh();
        let Some(gone) = self.gone(files, &mut r) else { return r };

        let start = Instant::now();
        unsafe {
            analyze(&*db, before.keys().filter(|o| !gone.contains(o)).copied().collect());
        }
        let touched: HashSet<InferBodyId<'db>> =
            before.iter().filter(|(o, s)| !gone.contains(o) && self.stamp(**o) != **s).map(|(o, _)| *o).collect();
        let mut diff = Diff { gone, touched, ..Default::default() };
        self.compare(&mut diff);
        self.spread_to_futures(&mut diff, r.wide);
        self.report(&diff, &mut r);
        if r.wide {
            self.changes.epoch.set(self.changes.epoch.get() + 1);
            if !self.same_layouts(&diff, &mut r) {
                return r;
            }
        }
        let again = self.replace_code(&diff, &mut r);
        r.times[1] = start.elapsed();

        // Translating right away shows the errors without waiting for the next call.
        let start = Instant::now();
        for e in again {
            match self.code(e) {
                Ok(_) => {}
                Err(m) => r.broken.push((self.name(&e.inst), m)),
            }
        }
        r.broken.sort();
        r.broken.dedup();
        r.warnings.sort();
        r.warnings.dedup();
        r.changed.sort();
        r.times[2] = start.elapsed();
        r
    }
    /// Gives the new texts to rust-analyzer. Returns the files added or removed, and whether a `mod` led to them.
    unsafe fn write_files(&self, db: *mut RootDatabase, files: &[Edit], r: &mut Report) -> Vec<(vfs::FileId, bool)> {
        let mut change = ChangeWithProcMacros::default();
        let mut moved = vec![];
        r.idle = true;
        for Edit { file: f, text, new } in files {
            if new.is_some() || text.is_none() {
                let used = new.is_none() && self.is_module(*f);
                moved.push((*f, used));
                unsafe {
                    self.set_root(db, *f, new.as_ref());
                }
                if new.is_some() || !used {
                    change.change_file(
                        *f,
                        text.as_ref()
                            .map(|t| crate::front::project::fix(self.cx.db, *f, t).unwrap_or_else(|| t.clone())),
                    );
                    continue;
                }
            }
            r.idle = false;
            let text = text.as_deref().unwrap_or_default();
            let (old, new) = (shape(self.cx.db.file_text(*f).text(self.cx.db)), shape(text));
            for (name, def) in &old.types {
                if new.types.get(name) != Some(def) {
                    r.restart = Some(format!("type {name} changed"));
                }
            }
            r.wide |= old.rest != new.rest;
            // The compiled code of a native dependency cannot be replaced.
            if let Some(b) = &self.bridge
                && base_db::relevant_crates(self.cx.db, *f).iter().any(|k| b.runs(*k))
            {
                r.restart = Some("a dependency that runs natively changed".into());
            }
            change.change_file(
                *f,
                Some(crate::front::project::fix(self.cx.db, *f, text).unwrap_or_else(|| text.to_owned())),
            );
        }
        // The other threads wait for the lock, outside any query: the database is ours.
        unsafe {
            (*db).apply_change(change);
        }
        moved
    }
    /// A file added or removed only counts if the program contains it.
    fn look_at_modules(&self, moved: Vec<(vfs::FileId, bool)>, files: &[Edit], r: &mut Report) {
        for (f, used) in moved {
            if used || self.is_module(f) {
                r.wide = true;
                r.idle = false;
            } else if files.iter().any(|e| e.file == f && e.text.is_some()) {
                let path = files
                    .iter()
                    .find_map(|e| if e.file == f { e.new.as_ref() } else { None })
                    .map_or_default(|n| n.0.to_string());
                r.warnings.push(format!("no `mod` leads to {path}"));
            }
        }
    }
    /// Bodies that no longer exist, forgotten everywhere. `None`: the program must be restarted.
    fn gone(&self, files: &[Edit], r: &mut Report) -> Option<HashSet<InferBodyId<'db>>> {
        // Asking rust-analyzer about them would make it panic. A dependency loses nothing, and
        // checking it would rebuild the tree of all its files.
        let mut modules: HashMap<base_db::Crate, HashSet<ModuleId>> = HashMap::new();
        let mut nodes: HashMap<(HirFileId, span::ErasedFileAstId), bool> = HashMap::new();
        // When only bodies changed, what the other files define is still there: checking it all would take longer than the
        // rest of the reload.
        let (wide, mut edited) = (r.wide, HashMap::<HirFileId, bool>::new());
        let mut within = |p: &Place| {
            p.nodes.iter().any(|(f, _)| {
                *edited.entry(*f).or_insert_with(|| {
                    let f = f.original_file(self.cx.db).file_id(self.cx.db);
                    files.iter().any(|e| e.file == f)
                })
            })
        };
        let mut lost = |p: &Place| {
            self.is_local(p.krate)
                && (wide || within(p))
                && (!modules
                    .entry(p.krate)
                    .or_insert_with(|| crate_def_map(self.cx.db, p.krate).modules().map(|m| m.0).collect())
                    .contains(&p.module)
                    || !p.nodes.iter().rev().all(|n| *nodes.entry(*n).or_insert_with(|| self.node_exists(n.0, n.1))))
        };
        let mut known = self.changes.known.borrow_mut();
        if known.types.values().any(&mut lost) {
            r.restart = Some("a type in use is gone".into());
            return None;
        }
        let gone: HashSet<InferBodyId<'db>> = known.bodies.iter().filter(|(_, p)| lost(p)).map(|p| *p.0).collect();
        // If they come back, they will have to be collected again.
        if !gone.is_empty() {
            known.bodies.retain(|o, _| !gone.contains(o));
            known.seen.retain(|o| !gone.contains(o));
            known.seen_types.clear();
            known.seen_insts.clear();
        }
        drop(known);
        r.gone = gone
            .iter()
            .filter_map(|o| match o {
                InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f)) => Some(*f),
                _ => None,
            })
            .collect();
        self.bodies.borrow_mut().retain(|k, _| !gone.contains(&self.owner(k)));
        self.cx.coroutines.borrow_mut().retain(|k, _| !gone.contains(&self.body_of(&k.0)));
        self.locations.retain_functions(|f| !gone.contains(&InferBodyId::from(f)));
        self.locations.retain_functions(|f| !self.is_local(f.krate(self.cx.db)));
        Some(gone)
    }
    fn body_of(&self, c: &InternedCoroutineId<'db>) -> InferBodyId<'db> {
        c.loc(self.cx.db).owner
    }
    /// Translates again the bodies computed again, and keeps those whose IL really differs.
    fn compare(&self, d: &mut Diff<'db>) {
        let Diff { touched, changed, resigned, .. } = d;
        let keys: Vec<Key<'db>> =
            self.bodies.borrow().keys().filter(|k| touched.contains(&self.owner(k))).copied().collect();
        // A modified body takes its closures and constants along: their numbers no longer have the same meaning.
        for k in keys.iter().filter(|k| matches!(k, Key::Item(_))) {
            let o = self.owner(k);
            let Some(old) = self.bodies.borrow_mut().remove(k) else { continue };
            let new = self.body(*k);
            if let InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f)) = o
                && let (Ok(a), Ok(b)) = (&*old, &*new)
                && (a.args != b.args || a.locals[..=a.args] != b.locals[..=b.args])
            {
                resigned.insert(f);
            }
            if *old != *new {
                changed.insert(o);
            }
        }
        for k in keys.iter().filter(|k| !matches!(k, Key::Item(_))) {
            if changed.contains(&self.owner(k)) {
                continue;
            }
            let old = self.bodies.borrow_mut().remove(k);
            if old.is_some_and(|old| *old != *self.body(*k)) {
                changed.insert(self.owner(k));
            }
        }
        let futures: Vec<_> =
            self.cx.coroutines.borrow().keys().filter(|k| touched.contains(&self.body_of(&k.0))).copied().collect();
        for k in futures {
            let o = self.body_of(&k.0);
            if changed.contains(&o) {
                continue;
            }
            let old = self.cx.coroutines.borrow_mut().remove(&k);
            if old.is_some_and(|old| old != self.cx.coroutine(k.0, k.1)) {
                changed.insert(o);
            }
        }
        self.bodies.borrow_mut().retain(|k, _| matches!(k, Key::Item(_)) || !changed.contains(&self.owner(k)));
        self.cx.coroutines.borrow_mut().retain(|k, _| !changed.contains(&self.body_of(&k.0)));
    }
    /// Futures whose layout changed: a future contains those it awaits.
    fn spread_to_futures(&self, d: &mut Diff<'db>, wide: bool) {
        let mut dead: HashSet<Ty<'db>> = HashSet::new();
        let known: Vec<_> = self.cx.futures.borrow().iter().map(|(t, f)| (*t, f.clone())).collect();
        loop {
            let hit = |x: Def<'db>| d.replaced(&x) || matches!(x, Def::Future(_, t) if dead.contains(&t));
            let more: Vec<_> = known
                .iter()
                .filter(|(t, f)| {
                    !dead.contains(t) && (self.mentions(*t, &hit) || f.iter().any(|f| self.mentions(*f, &hit)))
                })
                .map(|p| p.0)
                .collect();
            if more.is_empty() {
                break;
            }
            dead.extend(more);
        }
        self.cx.futures.borrow_mut().retain(|t, _| !wide && !dead.contains(t));
        if !dead.is_empty() {
            // rust-analyzer sometimes replaced `impl Future` by the future itself, whose number changed.
            let hit = |x: Def<'db>| d.replaced(&x);
            let stale = |b: &Body<'db>| {
                b.locals.iter().any(|t| self.mentions(*t, &hit))
                    || b.blocks.iter().any(
                        |b| matches!(&b.term, Term::Call { func: Callee::Fn(_, a), .. } if self.mentions(*a, &hit)),
                    )
            };
            let mine = |o: InferBodyId<'db>| self.is_local(owner_crate(self, o));
            self.bodies.borrow_mut().retain(|k, b| !(mine(self.owner(k)) && b.as_ref().as_ref().is_ok_and(stale)));
            self.cx.coroutines.borrow_mut().retain(|k, c| {
                !(mine(self.body_of(&k.0))
                    && c.as_ref().is_ok_and(|c| {
                        stale(&c.poll) || stale(&c.drop) || c.fields.iter().any(|t| self.mentions(*t, &hit))
                    }))
            });
        }
        // The remaining futures must stay known: the next reload will start from them.
        if wide {
            for (t, _) in known.iter().filter(|k| !dead.contains(&k.0)) {
                let _ = self.cx.future(*t);
            }
        }
        d.dead = dead;
    }
    /// Tells the user what changes, and finds out whether the change goes beyond the bodies.
    fn report(&self, d: &Diff<'db>, r: &mut Report) {
        for o in &d.changed {
            match *o {
                InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f)) => {
                    let s = FunctionSignature::of(self.cx.db, f);
                    r.changed.push(s.name.as_str().to_owned());
                    // A function can be used to compute a constant, or hide an `impl Trait` type.
                    r.wide |= s.is_const() || self.returns_opaque(f);
                }
                InferBodyId::DefWithBodyId(DefWithBodyId::StaticId(s)) => {
                    let name = StaticSignature::of(self.cx.db, s).name.as_str().to_owned();
                    if self.constants.get(&Inst::Static(s)).is_some() {
                        r.statics = true;
                        r.warnings.push(format!("the new initial value of {name} needs a restart"));
                    }
                }
                _ => r.wide = true,
            }
        }
    }
    /// A type that depends on a constant or an `impl` may have moved without its definition changing. False: the program must be
    /// restarted.
    fn same_layouts(&self, diff: &Diff<'db>, r: &mut Report) -> bool {
        let lost = |d: Def<'db>| match d {
            Def::Fn(f) => diff.gone.contains(&InferBodyId::from(f)),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => diff.gone.contains(&o),
            Def::Type(_) => false,
        };
        self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
        let local = |d: Def<'db>| self.in_workspace(d);
        let mut old: Vec<_> = self
            .cx
            .layouts
            .borrow()
            .iter()
            .filter(|(t, _)| self.mentions(**t, &local))
            .map(|(t, l)| (*t, *l))
            .collect();
        for (t, _) in &old {
            self.cx.layouts.borrow_mut().remove(t);
        }
        // The name of a type says more than the length of one of its arrays.
        old.sort_by_key(|(t, _)| !matches!(t.kind(), TyKind::Adt(..)));
        for (t, l) in old {
            if self.mentions(t, &|d| {
                matches!(d, Def::Closure(o) | Def::Future(o, _) if diff.changed.contains(&o))
                    || matches!(d, Def::Future(_, t) if diff.dead.contains(&t))
            }) {
                continue;
            }
            // A type of the old code can name a place that no longer exists: its values stay with that code.
            let mut moved = false;
            holds(|| moved = self.cx.layout(t).is_ok_and(|n| n != l));
            if moved {
                // The length that is still to be computed would only print as an internal number.
                let what = if matches!(t.kind(), TyKind::Array(..)) { "an array".to_owned() } else { format!("{t:?}") };
                r.restart = Some(format!("the layout of {what} changed"));
                return false;
            }
        }
        true
    }
    /// Withdraws the code that is no longer right. Returns the functions to translate again.
    fn replace_code(&self, diff: &Diff<'db>, r: &mut Report) -> Vec<&'db Entry<'db>> {
        self.tiers.reloading();
        let polls: HashSet<_> = diff.dead.iter().filter_map(|t| crate::il::coroutine::of(*t)).collect();
        let polled = |i: &Inst<'db>| matches!(*i, Inst::Poll(c, m, a) if polls.contains(&(c, m, a)));
        // The existing closure values keep the old code: the new one takes new slots.
        let retire = |d: Def<'db>| diff.replaced(&d) || matches!(d, Def::Future(_, t) if diff.dead.contains(&t));
        let ended = |d: Def<'db>| matches!(d, Def::Future(o, t) if diff.dead.contains(&t) || diff.changed.contains(&o) || diff.gone.contains(&o));
        let workspace = |d: Def<'db>| self.in_workspace(d);
        let (mut again, mut renewed) = (vec![], vec![]);
        let mut entries = self.entries.borrow_mut();
        let mut out = vec![];
        for (i, e) in entries.iter() {
            // The existing futures have a place for the old result of this function: it stays theirs.
            let gives = !diff.dead.is_empty()
                && match (e.gives.get(), i) {
                    (Some(t), _) => self.mentions(t, &ended),
                    // Asking rust-analyzer about a function that no longer exists would make it panic.
                    (None, Inst::Fn(f, a))
                        if e.code().is_none()
                            && !diff.gone.contains(&InferBodyId::from(*f))
                            && self.returns_opaque(*f) =>
                    {
                        self.mentions(self.output(*f, *a), &ended)
                    }
                    _ => false,
                };
            if gives || polled(i) || self.inst_mentions(i, &retire) {
                out.push(*i);
                continue;
            }
            let hit = matches!(i, Inst::Fn(f, _) if diff.changed.contains(&InferBodyId::from(*f)));
            if hit || r.wide && self.inst_mentions(i, &workspace) {
                if let Some(c) = e.withdraw() {
                    c.retire();
                    if hit {
                        again.push(*e);
                    }
                }
            } else if r.wide
                && let Some(c) = e.code()
            {
                c.forget_targets();
                // The machine code contains its virtual targets: the next calls will have a new one.
                if c.heads.len() + c.addr.get() != 0 && c.ops.iter().any(|o| matches!(o, Op::CallDyn(_))) {
                    e.withdraw();
                    c.retire();
                }
            }
        }
        let mut old = HashMap::new();
        for i in out {
            let Some(e) = entries.remove(&i) else { continue };
            old.insert(i, e);
            if let Inst::Poll(c, ..) = i
                && e.code().is_some()
                && diff.changed.contains(&self.body_of(&c))
            {
                r.warnings.push(format!(
                    "futures already created keep the old code of {}",
                    self.owner_name(self.body_of(&c))
                ));
            }
            if matches!(i, Inst::Fn(f, _) if diff.changed.contains(&InferBodyId::from(f)) && !diff.resigned.contains(&f))
            {
                renewed.push(i);
            }
            match e.code() {
                Some(c) => c.retire(),
                // Never translated, and its source no longer exists: the old code can still call it.
                None if matches!(i, Inst::Fn(f, _) if diff.gone.contains(&InferBodyId::from(f))) => {
                    e.publish(Box::leak(Box::new(Code::trap("{removed function}".into(), "removed function".into()))));
                }
                // Translated now, it would believe that the future has its new layout.
                None if !diff.dead.is_empty()
                    && (e.gives.get().is_some()
                        || polled(&i)
                        || self.inst_mentions(&i, &ended)
                        || matches!(i, Inst::Fn(f, _) if self.returns_opaque(f))) =>
                {
                    e.publish(self.outdated(e));
                }
                None => {}
            }
        }
        // An old `dyn` keeps its old methods.
        let old = std::rc::Rc::new(old);
        for (t, v) in self.vtables.borrow().iter() {
            if self.mentions(*t, &retire) {
                unsafe {
                    (**v).old.set(Some(Box::leak(Box::new(old.clone()))));
                }
            }
        }
        drop(entries);
        again.extend(renewed.into_iter().map(|i| self.entry(i)));
        self.constants.retain(|i| {
            !(self.inst_mentions(i, &retire)
                || r.wide && !matches!(i, Inst::Static(_)) && self.inst_mentions(i, &workspace))
        });
        self.vtables.borrow_mut().retain(|t, _| !self.mentions(*t, &retire));
        self.preparation
            .retain(&mut |t| !self.mentions(t, &retire), &mut |f, a| !retire(Def::Fn(f)) && !self.mentions(a, &retire));
        self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &retire));
        let moved: HashSet<_> = diff.touched.union(&diff.gone).copied().collect();
        self.move_locations(&moved, &diff.changed.union(&diff.gone).copied().collect());
        again
    }
    /// Switches to another project loaded in the same database, or to another version of this one, whose files are `files`.
    /// What depends solely on the crates of `kept`, which both see the same way, remains, and so does what `depend`
    /// recognizes in the others. No program must be running. Returns the number of functions kept, and how many there were.
    pub fn switch(
        &mut self,
        project: &std::path::Path,
        krate: base_db::Crate,
        files: &[vfs::FileId],
        kept: &HashSet<base_db::Crate>,
        delta: &depend::Delta,
    ) -> (usize, usize) {
        self.tiers.reloading();
        self.set_libs(Some(project));
        self.look_from(krate);
        self.changes.version.set(self.changes.version.get() + 1);
        self.changes.epoch.set(self.changes.epoch.get() + 1);
        self.locked(|| self.keep_only(files, kept, delta))
    }
    /// Translates from now on as seen by this crate: only the implementations of the crates that it uses are found. What is
    /// already translated remains. No program must be running.
    pub fn look_from(&mut self, krate: base_db::Crate) {
        let (layouts, coroutines, futures, rec) = (
            std::mem::take(&mut self.cx.layouts),
            std::mem::take(&mut self.cx.coroutines),
            std::mem::take(&mut self.cx.futures),
            std::mem::take(&mut self.cx.rec),
        );
        self.cx = crate::il::ty::Cx::new(self.cx.db, crate::il::ty::Cx::env_empty(krate), false);
        (self.cx.layouts, self.cx.coroutines, self.cx.futures, self.cx.rec) = (layouts, coroutines, futures, rec);
    }
    /// Forgets what the new sources make wrong.
    fn keep_only(
        &self,
        files: &[vfs::FileId],
        kept: &HashSet<base_db::Crate>,
        delta: &depend::Delta,
    ) -> (usize, usize) {
        *self.changes.known.borrow_mut() = Default::default();
        self.locations.retain_functions(|_| false);
        let Some(v) = self.judge(files, kept, delta) else {
            // Without notes, a dependency with other options changes everything above it.
            let mut lost: HashSet<base_db::Crate> = delta.options.iter().map(|o| o.0).collect();
            for k in base_db::all_crates(self.cx.db).iter() {
                if k.data(self.cx.db).dependencies.iter().any(|d| lost.contains(&d.crate_id)) {
                    lost.insert(*k);
                }
            }
            return self.switch_crates(&kept.difference(&lost).copied().collect());
        };
        let had = self.entries.borrow().values().filter(|e| e.code().is_some()).count();
        self.bodies.borrow_mut().retain(|k, _| v.body(self, self.owner(k)));
        self.locations.retain(|o| v.owner(self, o));
        self.unlocate();
        self.entries.borrow_mut().retain(|i, e| {
            if !v.entry(self, i) {
                return false;
            }
            // The functions that call it keep the address of its slot: only the code goes away. Optimized code contains
            // that of other functions.
            if let Some(c) = e.code()
                && !(v.code(self, i) && c.inlined.iter().all(|e| v.code(self, &e.inst)))
            {
                c.retire();
                e.withdraw();
                e.gives.set(None);
            }
            true
        });
        self.constants.retain(|i| v.value(self, i));
        self.vtables.borrow_mut().retain(|t, _| v.ty(self, *t));
        self.preparation.retain(&mut |t| v.ty(self, t), &mut |f, a| {
            v.owner(self, f.into()) && a.iter().filter_map(|a| a.ty()).all(|t| v.ty(self, t))
        });
        self.type_ids.borrow_mut().retain(|t, _| v.ty(self, *t));
        self.cx.layouts.borrow_mut().retain(|t, _| v.ty(self, *t));
        self.cx.coroutines.borrow_mut().retain(|k, _| v.body(self, k.0.loc(self.cx.db).owner));
        self.cx.futures.borrow_mut().retain(|t, _| v.ty(self, *t));
        self.changes.unseen.set(true);
        (self.entries.borrow().values().filter(|e| e.code().is_some()).count(), had)
    }
    /// Without notes, only the crates decide.
    fn switch_crates(&self, kept: &HashSet<base_db::Crate>) -> (usize, usize) {
        let had = self.entries.borrow().values().filter(|e| e.code().is_some()).count();
        // The crate comes from the source file. Asking its module would not do: that of a block belongs to a body that
        // rust-analyzer may be about to compute again, and it refuses to replace what has just been read.
        let files: RefCell<HashMap<HirFileId, bool>> = Default::default();
        let keeps = |o: Option<HirFileId>| {
            o.is_some_and(|f| {
                if let Some(k) = files.borrow().get(&f) {
                    return *k;
                }
                let mut all = vec![];
                // A file absent from the new project no longer has a crate: what it defined is lost.
                let known = holds(|| {
                    all = match f.macro_file() {
                        Some(m) => vec![m.loc(self.cx.db).krate],
                        None => base_db::relevant_crates(self.cx.db, f.original_file(self.cx.db).file_id(self.cx.db))
                            .to_vec(),
                    }
                });
                let k = known && !all.is_empty() && all.iter().all(|k| kept.contains(k));
                files.borrow_mut().insert(f, k);
                k
            })
        };
        let lost = |d: Def<'db>| !keeps(self.source(&d));
        self.bodies.borrow_mut().retain(|k, _| keeps(self.source(&Def::Item(self.owner(k)))));
        self.locations.retain(|o| keeps(self.source(&Def::Item(o))));
        self.entries.borrow_mut().retain(|i, _| !self.inst_mentions(i, &lost));
        self.constants.retain(|i| !self.inst_mentions(i, &lost));
        self.vtables.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
        self.type_ids.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
        self.preparation
            .retain(&mut |t| !self.mentions(t, &lost), &mut |f, a| !lost(Def::Fn(f)) && !self.mentions(a, &lost));
        self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
        self.cx.coroutines.borrow_mut().retain(|k, _| keeps(self.source(&Def::Item(k.0.loc(self.cx.db).owner))));
        // A reload looks here for which futures contain others: those whose layout remains must remain.
        self.cx
            .futures
            .borrow_mut()
            .retain(|t, f| !self.mentions(*t, &lost) && !f.iter().any(|f| self.mentions(*f, &lost)));
        (self.entries.borrow().values().filter(|e| e.code().is_some()).count(), had)
    }
    /// Changes project for the C libraries.
    pub fn set_libs(&mut self, project: Option<&std::path::Path>) {
        self.foreign.set_libs(project);
    }
    /// Adds or removes a file from the root of its package, without touching the other roots.
    unsafe fn set_root(&self, db: *mut RootDatabase, f: vfs::FileId, new: Option<&(vfs::VfsPath, vfs::FileId)>) {
        let shared = self.cx.db;
        let id = shared.file_source_root(new.map_or(f, |n| n.1)).source_root_id(shared);
        let root = shared.source_root(id).source_root(shared);
        let mut set = vfs::file_set::FileSet::default();
        for g in root.iter().filter(|g| *g != f) {
            if let Some(p) = root.path_for_file(&g) {
                set.insert(g, p.clone());
            }
        }
        if let Some((path, _)) = new {
            set.insert(f, path.clone());
        }
        let (root, d) = if root.is_library {
            (SourceRoot::new_library(set), salsa::Durability::MEDIUM)
        } else {
            (SourceRoot::new_local(set), salsa::Durability::LOW)
        };
        unsafe {
            if new.is_some() {
                (*db).set_file_source_root_with_durability(f, id, d);
            }
            (*db).set_source_root_with_durability(id, triomphe::Arc::new(root), d);
        }
    }
    /// Code of a function never run, whose version known to the old futures no longer exists.
    fn outdated(&self, e: &'db Entry<'db>) -> &'db Code<'db> {
        Box::leak(Box::new(Code::trap(
            self.name(&e.inst),
            "this version, needed by a future created before the reload, had never run: restart the program".into(),
        )))
    }
    /// Method of an old `dyn`: the one it had before the reload.
    pub fn old_method(&self, old: &HashMap<Inst<'db>, &'db Entry<'db>>, i: Inst<'db>) -> &'db Entry<'db> {
        if let Some(e) = old.get(&i) {
            return e;
        }
        let e: &'db Entry<'db> = Box::leak(Box::new(Entry::new(i)));
        e.publish(self.outdated(e));
        e
    }
    fn returns_opaque(&self, f: FunctionId) -> bool {
        let t = self
            .cx
            .db
            .callable_item_signature(CallableDefId::FunctionId(f))
            .instantiate_identity()
            .skip_norm_wip()
            .skip_binder()
            .output();
        struct Opaque;
        impl<'db> TypeVisitor<DbInterner<'db>> for Opaque {
            type Result = ControlFlow<()>;
            fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
                if matches!(t.kind(), TyKind::Alias(a) if matches!(a.kind, rustc_type_ir::AliasTyKind::Opaque { .. })) {
                    ControlFlow::Break(())
                } else {
                    t.super_visit_with(self)
                }
            }
        }
        t.visit_with(&mut Opaque).is_break()
    }
}

#[cfg(test)]
mod tests {
    use super::{shape, syntax_error};
    #[test]
    fn scope_of_a_change() {
        let base = shape(
            "struct S { a: u8 } const N: u8 = 1; fn f() -> u8 { 1 } impl Clone for S { fn clone(&self) -> S { S { a: 0 } } } static X: u8 = 3;",
        );
        let same = |t: &str| {
            let s = shape(t);
            (s.types == base.types, s.rest == base.rest)
        };
        assert_eq!(
            same(
                "struct S { a: u8 } const N: u8 = 1; fn f() -> u16 { 2 } fn g() {} impl Clone for S { fn clone(&self) -> S { S { a: 1 } } } static X: u8 = 4; // fin"
            ),
            (true, true)
        );
        assert_eq!(
            same(
                "struct S { a: u8 } const N: u8 = 2; fn f() -> u8 { 1 } impl Clone for S { fn clone(&self) -> S { S { a: 0 } } } static X: u8 = 3;"
            ),
            (true, false)
        );
        assert_eq!(
            same(
                "struct S { a: u16 } const N: u8 = 1; fn f() -> u8 { 1 } impl Clone for S { fn clone(&self) -> S { S { a: 0 } } } static X: u8 = 3;"
            ),
            (false, true)
        );
        assert_eq!(syntax_error("fn f() {\n let x = ;\n}").map(|e| e.0), Some(2));
    }
}
