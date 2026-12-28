//! Translation ahead of time, in the base of the service: the sessions created by `fork` share its result.
//!
//! From `main`, the calls give the functions to translate, except those made through a `dyn Trait`: their target depends
//! on the value. Preparation therefore notes which types become which `dyn`, and which methods are called on it.
use std::{
    cell::Cell,
    collections::{HashMap, HashSet},
    hash::{DefaultHasher, Hash, Hasher},
    ops::ControlFlow,
    time::{Duration, Instant},
};

use hir_def::{AssocItemId, CallableDefId, FunctionId, HasModule, Lookup, ModuleDefId};
use hir_expand::HirFileId;
use hir_ty::{
    InferBodyId,
    next_solver::{Const, DbInterner, GenericArgs, Ty, TyKind},
};
use rustc_type_ir::{ExistentialPredicate, TypeSuperVisitable, TypeVisitable, TypeVisitor, inherent::IntoKind};

use crate::{
    codegen::{
        bytecode::{Code, Entry, Op},
        generate::{To, resolve},
    },
    il::Inst,
    runtime::{machine::Machine, sync::Table},
};

/// State of the translation ahead of time.
#[derive(Default)]
pub struct Preparation<'db> {
    /// Translated ahead of time, without the C libraries: a failure must not be recorded.
    active: Cell<bool>,
    /// C symbols looked up in vain during that time.
    lacking: Cell<u32>,
    /// What the code does with `dyn` is noted, from the first preparation on.
    noting: Cell<bool>,
    virtuals: Table<Virtuals<'db>>,
}
impl<'db> Preparation<'db> {
    pub fn is_active(&self) -> bool {
        self.active.get()
    }
    /// For a machine that only translates.
    pub fn activate(&self) {
        self.active.set(true);
    }
    /// A C symbol is missing: normal in a base, which does not know yet for which project.
    pub fn lacks(&self) {
        if self.active.get() {
            self.lacking.set(self.lacking.get() + 1);
        }
    }
    pub fn lacking(&self) -> u32 {
        self.lacking.get()
    }
    /// Keeps what the code does with `dyn`, for these types and these methods only.
    pub fn retain(
        &self,
        ty: &mut dyn FnMut(Ty<'db>) -> bool,
        call: &mut dyn FnMut(FunctionId, GenericArgs<'db>) -> bool,
    ) {
        self.virtuals.borrow_mut().retain(ty, call);
    }
}

/// For each `dyn` type, without its lifetimes: the types that become it, and the methods called on it.
#[derive(Default)]
struct Virtuals<'db>(HashMap<Ty<'db>, Object<'db>>, Memo<'db>);
#[derive(Default)]
struct Object<'db> {
    types: Vec<Ty<'db>>,
    calls: Vec<(FunctionId, GenericArgs<'db>)>,
    seen: (HashSet<Ty<'db>>, HashSet<(FunctionId, GenericArgs<'db>)>),
    /// Types and calls already combined.
    done: (usize, usize),
}
impl<'db> Virtuals<'db> {
    /// After a reload: what remains is combined again.
    pub(crate) fn retain(
        &mut self,
        t: &mut dyn FnMut(Ty<'db>) -> bool,
        call: &mut dyn FnMut(FunctionId, GenericArgs<'db>) -> bool,
    ) {
        self.1 = Memo::default();
        self.0.retain(|d, _| t(*d));
        for o in self.0.values_mut() {
            o.types.retain(|x| t(*x));
            o.calls.retain(|(f, a)| call(*f, *a));
            o.seen = (o.types.iter().copied().collect(), o.calls.iter().copied().collect());
            o.done = (0, 0);
        }
    }
}

/// Recognizes a function from one process to another, with its generic parameters. Two functions that would be confused
/// only cost a useless translation.
pub(crate) struct Prints<'a, 'db> {
    m: &'a Machine<'db>,
    memo: Memo<'db>,
}
/// Prints already computed, valid until the next reload.
#[derive(Default)]
struct Memo<'db> {
    types: HashMap<Ty<'db>, u64>,
    bodies: HashMap<InferBodyId<'db>, u64>,
    files: HashMap<HirFileId, u64>,
}
/// The direct components of a type or a list.
struct Parts<'b, 'a, 'db>(&'b mut Prints<'a, 'db>, &'b mut DefaultHasher);
impl<'db> TypeVisitor<DbInterner<'db>> for Parts<'_, '_, 'db> {
    type Result = ControlFlow<()>;
    fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
        self.0.ty(t).hash(self.1);
        ControlFlow::Continue(())
    }
    fn visit_const(&mut self, c: Const<'db>) -> ControlFlow<()> {
        let s = format!("{c:?}");
        if !s.contains("Id(") {
            s.hash(self.1);
        }
        ControlFlow::Continue(())
    }
}
impl<'a, 'db> Prints<'a, 'db> {
    pub(crate) fn machine(&self) -> &'a Machine<'db> {
        self.m
    }
    pub(crate) fn new(m: &'a Machine<'db>) -> Self {
        Prints { m, memo: Memo::default() }
    }
    fn node(&mut self, (file, id): (HirFileId, span::ErasedFileAstId)) -> u64 {
        let db = self.m.cx.db;
        let f = *self.memo.files.entry(file).or_insert_with(|| {
            let file = file.original_file(db).file_id(db);
            let path = db
                .source_root(db.file_source_root(file).source_root_id(db))
                .source_root(db)
                .path_for_file(&file)
                .map(|p| p.to_string());
            crate::front::project::digest(path.unwrap_or_default().as_bytes())
        });
        let mut h = DefaultHasher::new();
        (f, id.into_raw()).hash(&mut h);
        h.finish()
    }
    pub(crate) fn body(&mut self, o: InferBodyId<'db>) -> u64 {
        if let Some(n) = self.memo.bodies.get(&o) {
            return *n;
        }
        let n = self.m.place(o).and_then(|p| p.nodes.first().copied()).map_or(0, |n| self.node(n));
        self.memo.bodies.insert(o, n);
        n
    }
    pub(crate) fn ty(&mut self, t: Ty<'db>) -> u64 {
        if let Some(n) = self.memo.types.get(&t) {
            return *n;
        }
        let db = self.m.cx.db;
        let mut h = DefaultHasher::new();
        std::mem::discriminant(&t.kind()).hash(&mut h);
        match t.kind() {
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => format!("{t:?}").hash(&mut h),
            TyKind::Ref(_, _, m) | TyKind::RawPtr(_, m) => m.is_mut().hash(&mut h),
            TyKind::Adt(a, _) => {
                let p = self.m.type_place(a.def_id());
                if let Some(n) = p.nodes.first() {
                    self.node(*n).hash(&mut h);
                }
            }
            TyKind::FnDef(d, _) => match d.0 {
                CallableDefId::FunctionId(f) => self.body(f.into()).hash(&mut h),
                CallableDefId::StructId(s) => self
                    .node({
                        let l = s.lookup(db);
                        (l.id.file_id, l.id.value.erase())
                    })
                    .hash(&mut h),
                CallableDefId::EnumVariantId(v) => self
                    .node({
                        let l = v.lookup(db);
                        (l.id.file_id, l.id.value.erase())
                    })
                    .hash(&mut h),
            },
            TyKind::Closure(c, _) => {
                let l = c.0.loc(db);
                (self.body(l.owner), format!("{:?}", l.expr)).hash(&mut h);
            }
            TyKind::CoroutineClosure(c, _) => {
                let l = c.0.loc(db);
                (self.body(l.owner), format!("{:?}", l.expr)).hash(&mut h);
            }
            TyKind::Coroutine(c, _) => {
                let l = c.0.loc(db);
                (self.body(l.owner), format!("{:?}", l.expr)).hash(&mut h);
            }
            TyKind::Dynamic(ps, _) => {
                for p in ps {
                    if let ExistentialPredicate::Trait(t) = p.skip_binder() {
                        let l = t.def_id.0.lookup(db);
                        self.node((l.id.file_id, l.id.value.erase())).hash(&mut h);
                    }
                }
            }
            _ => {}
        }
        let _ = t.super_visit_with(&mut Parts(self, &mut h));
        let n = h.finish();
        self.memo.types.insert(t, n);
        n
    }
    pub(crate) fn inst(&mut self, i: &Inst<'db>) -> u64 {
        let db = self.m.cx.db;
        let mut h = DefaultHasher::new();
        std::mem::discriminant(i).hash(&mut h);
        let args = |p: &mut Self, a: GenericArgs<'db>, h: &mut DefaultHasher| {
            let _ = a.visit_with(&mut Parts(p, h));
        };
        match *i {
            Inst::Fn(f, a) => {
                self.body(f.into()).hash(&mut h);
                args(self, a, &mut h);
            }
            Inst::Closure(c, a) => {
                let l = c.loc(db);
                (self.body(l.owner), format!("{:?}", l.expr)).hash(&mut h);
                args(self, a, &mut h);
            }
            Inst::Poll(c, m, a) => {
                let l = c.loc(db);
                (self.body(l.owner), format!("{:?}", l.expr), m).hash(&mut h);
                args(self, a, &mut h);
            }
            Inst::Const(c, a) => {
                self.body(c.into()).hash(&mut h);
                args(self, a, &mut h);
            }
            Inst::Static(s) => self.body(s.into()).hash(&mut h),
            Inst::Inline(o, e, r, a) => {
                (self.body(o), format!("{e:?}"), r).hash(&mut h);
                args(self, a, &mut h);
            }
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) => self.ty(t).hash(&mut h),
            Inst::CallShim { self_ty, args: a, ret, by_value } => {
                (self.ty(self_ty), self.ty(a), self.ty(ret), by_value).hash(&mut h);
            }
            Inst::Derive(_, f, t, a) => {
                format!("{f:?}").len().hash(&mut h);
                self.ty(t).hash(&mut h);
                args(self, a, &mut h);
            }
            Inst::StartPanic => {}
        }
        h.finish()
    }
}

fn is_machine(c: &Code<'_>) -> bool {
    matches!(c.ops.first(), Some(Op::Jit { .. }))
}

impl<'db> Machine<'db> {
    /// A value of type `t` becomes a `dyn`.
    pub(crate) fn note_object(&self, t: Ty<'db>, object: Ty<'db>) {
        if !self.preparation.noting.get() {
            return;
        }
        let mut v = self.preparation.virtuals.borrow_mut();
        let o = v.0.entry(self.cx.erase(object)).or_default();
        if o.seen.0.insert(t) {
            o.types.push(t);
        }
    }
    /// Method called on a `dyn`, which is the first parameter of `ga`.
    pub(crate) fn note_virtual(&self, f: FunctionId, ga: GenericArgs<'db>) {
        let Some(object) = self.preparation.noting.get().then(|| ga.as_slice()[0].ty()).flatten() else { return };
        let mut v = self.preparation.virtuals.borrow_mut();
        let o = v.0.entry(self.cx.erase(object)).or_default();
        if o.seen.1.insert((f, ga)) {
            o.calls.push((f, ga));
        }
    }
    /// Adds the methods that these calls can reach. Each combination is only looked at once.
    fn virtual_targets(&self) {
        let mut todo = vec![];
        for o in self.preparation.virtuals.borrow_mut().0.values_mut() {
            for (i, t) in o.types.iter().enumerate() {
                for (j, (f, ga)) in o.calls.iter().enumerate() {
                    if i >= o.done.0 || j >= o.done.1 {
                        todo.push((*t, *f, *ga));
                    }
                }
            }
            o.done = (o.types.len(), o.calls.len());
        }
        for (t, f, ga) in todo {
            let ga = GenericArgs::new_from_iter(ga.iter().enumerate().map(|(i, a)| if i == 0 { t.into() } else { a }));
            if let Ok(To::Inst(i)) = resolve(&self.cx, f, ga) {
                self.entry(i);
            }
        }
    }
    /// Number of translations and compilations made so far.
    pub fn work(&self) -> (usize, u32) {
        (self.upkeep.translated(), self.tiers.compiled())
    }
    /// Translated functions, hence called at least once or prepared, for `prepare`.
    pub fn used(&self) -> Vec<u64> {
        self.prints(|_| true)
    }
    /// Those that became machine code, for `heat`.
    pub fn hot(&self) -> Vec<u64> {
        self.prints(is_machine)
    }
    fn prints(&self, which: impl Fn(&Code<'db>) -> bool) -> Vec<u64> {
        self.locked(|| {
            let mut p = Prints::new(self);
            let mut v: Vec<u64> = self
                .entries
                .borrow()
                .values()
                .filter(|e| e.code.get().is_some_and(&which))
                .map(|e| self.known_print(&e.inst).unwrap_or_else(|| p.inst(&e.inst)))
                .collect();
            v.sort();
            v.dedup();
            v
        })
    }
    /// Turns these functions into machine code, if they are translated, for about `budget`. True when nothing remains.
    pub fn heat(&self, wanted: &HashSet<u64>, budget: Duration) -> bool {
        let end = Instant::now() + budget;
        let mut asked = vec![];
        let done = self.locked(|| {
            let mut p = Prints { m: self, memo: std::mem::take(&mut self.preparation.virtuals.borrow_mut().1) };
            let all: Vec<&'db Entry<'db>> = self.entries.borrow().values().copied().collect();
            let mut done = true;
            for e in all {
                let Some(c) = e.code.get().filter(|c| !is_machine(c) && !c.settled.get()) else { continue };
                if !wanted.contains(&p.inst(&e.inst)) {
                    continue;
                }
                if Instant::now() > end {
                    done = false;
                    break;
                }
                let c = self.speed_up(e, c);
                if c.opt.is_some() {
                    self.compile_alone(c);
                    asked.push(c);
                }
            }
            self.preparation.virtuals.borrow_mut().1 = p.memo;
            done
        });
        crate::codegen::jit::settle();
        self.locked(|| asked.iter().for_each(|c| self.compile_alone(c)));
        done
    }
    /// Notes, among the functions of `wanted`, those of this crate and of its dependencies that no type parameter completes:
    /// `prepare` starts from them too. The tests that will call them are not there yet.
    pub fn seed(&self, krate: base_db::Crate, wanted: &HashSet<u64>) {
        let db = self.cx.db;
        let mut below = HashSet::from([krate]);
        for k in base_db::all_crates(db).iter().rev().filter(|k| !k.data(db).target_kind.is_proc_macro()) {
            if below.contains(k) {
                below.extend(k.data(db).dependencies.iter().map(|d| d.crate_id));
            }
        }
        self.locked(|| {
            let mut p = Prints { m: self, memo: std::mem::take(&mut self.preparation.virtuals.borrow_mut().1) };
            for k in &below {
                let d = k.data(db);
                if d.origin.is_lang() || d.target_kind.is_proc_macro() {
                    continue;
                }
                for (_, m) in hir_def::nameres::crate_def_map(db, *k).modules() {
                    let free = m.scope.declarations().filter_map(|d| match d {
                        ModuleDefId::FunctionId(f) => Some(f),
                        _ => None,
                    });
                    let methods = m.scope.impls().flat_map(|i| &i.impl_items(db).items).filter_map(|i| match i.1 {
                        AssocItemId::FunctionId(f) => Some(f),
                        _ => None,
                    });
                    for f in free.chain(methods) {
                        let Some(args) = self.cx.only_lifetimes(f) else { continue };
                        let i = Inst::Fn(f, args);
                        if wanted.contains(&p.inst(&i)) {
                            self.entry(i);
                        }
                    }
                }
            }
            self.preparation.virtuals.borrow_mut().1 = p.memo;
        });
    }
    /// Translates ahead of time the functions of `wanted`, or all those that `main` can reach, for about `budget`. True
    /// when nothing remains.
    /// Only runs constants. `tried`: what has already been seen, failures included: those will be tried again at the call.
    pub fn prepare(
        &self,
        main: FunctionId,
        budget: Duration,
        wanted: Option<&HashSet<u64>>,
        tried: &mut HashSet<usize>,
    ) -> bool {
        let end = Instant::now() + budget;
        self.preparation.active.set(true);
        self.preparation.noting.set(true);
        let done = self.locked(|| {
            let start = crate::front::find::function(self.cx.db, base_db::LangCrateOrigin::Std, &["rt", "lang_start"]);
            if let Some(f) = start {
                let ret = self.cx.norm(
                    self.cx
                        .open(
                            self.cx
                                .db
                                .callable_item_signature(CallableDefId::FunctionId(main))
                                .instantiate_identity()
                                .skip_norm_wip(),
                        )
                        .output(),
                );
                self.entry(Inst::Fn(main, GenericArgs::empty()));
                self.entry(Inst::Fn(f, GenericArgs::new_from_slice(&[ret.into()])));
            }
            // Without their list, the functions that run before `main` would seem to come from nowhere.
            for s in self.before_main(main.krate(self.cx.db)) {
                if Instant::now() > end {
                    return false;
                }
                let _ = self.startup_functions(s);
            }
            let mut prints = Prints { m: self, memo: std::mem::take(&mut self.preparation.virtuals.borrow_mut().1) };
            let done = 'all: loop {
                let next = |tried: &HashSet<usize>| -> Vec<_> {
                    self.entries
                        .borrow()
                        .values()
                        .copied()
                        .filter(|e| e.code.get().is_none() && !tried.contains(&(*e as *const _ as usize)))
                        .collect()
                };
                let mut todo: Vec<&'db Entry<'db>> = next(tried);
                if todo.is_empty() {
                    self.virtual_targets();
                    todo = next(tried);
                }
                if todo.is_empty() {
                    break true;
                }
                for e in todo {
                    if Instant::now() > end {
                        break 'all false;
                    }
                    tried.insert(e as *const _ as usize);
                    if wanted.is_some_and(|w| !w.contains(&prints.inst(&e.inst))) {
                        continue;
                    }
                    let _ = self.code(e);
                }
            };
            self.preparation.virtuals.borrow_mut().1 = prints.memo;
            done
        });
        self.preparation.active.set(false);
        done
    }
}
