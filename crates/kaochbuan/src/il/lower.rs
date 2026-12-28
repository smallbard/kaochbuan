//! Translation of a typed body (HIR + inference of rust-analyzer) to generic IL.
//!
//! rust-analyzer's MIR is not used: the evaluation order, the lifetime of the
//! temporaries and the unwind paths are decided here.
use std::collections::HashMap;

use hir_def::{
    AdtId, CallableDefId, ConstId, DefWithBodyId, ExpressionStoreOwnerId, HasModule, ItemContainerId, Lookup,
    VariantId,
    expr_store::{Body as HirBody, ExpressionStore},
    hir::{
        ArithOp, Array, AsmOperand, BinaryOp, BindingAnnotation, BindingId, Expr, ExprId, LabelId, Literal, Pat, PatId,
        RecordSpread, Statement, UnaryOp,
    },
    item_tree::FieldsShape,
    resolver::{HasResolver, Resolver, ValueNs},
    signatures::ImplSignature,
};
use hir_ty::{
    Adjust, Adjustment, AutoBorrow, BindingMode, ByRef, InferBodyId, InferenceDiagnostic, InferenceResult,
    ParamEnvAndCrate, PointerCast,
    closure_analysis::{PlaceBase, ProjectionKind, UpvarCapture},
    db::{HirDatabase, InternedClosureId, InternedCoroutineId},
    method_resolution::CandidateId,
    next_solver::{GenericArgs, Ty, TyKind},
};
use rustc_type_ir::{
    ClosureKind,
    inherent::{GenericArgs as _, IntoKind},
};
use syntax::{
    AstNode, Edition,
    ast::{self, CmpOp, LogicOp, Ordering, RangeOp},
};

use crate::front::find::Sources;
use crate::{
    Res, bail,
    il::{coroutine::Coroutine, ty::Cx, *},
};

/// Place and its type.
#[derive(Clone, Debug)]
struct Pl<'db> {
    p: Place,
    ty: Ty<'db>,
}

#[derive(Default)]
struct Scope {
    /// Registers to drop, with the unwind block already built for each one.
    drops: Vec<(Local, Option<Block>)>,
}

struct Target<'db> {
    label: Option<LabelId>,
    is_loop: bool,
    dest: Pl<'db>,
    depth: usize,
    exit: Block,
    next: Block,
}

pub enum Root<'db> {
    Item(InferBodyId<'db>),
    Closure(InternedClosureId<'db>),
    Inline(InferBodyId<'db>, ExprId, bool),
    /// `async` body; `true`: its captures are those of an `async` closure consumed by the call.
    Coroutine(InternedCoroutineId<'db>, bool),
}

struct Lower<'a, 'db> {
    cx: Cx<'db>,
    store: &'a ExpressionStore,
    infer: &'a InferenceResult<'db>,
    owner: InferBodyId<'db>,
    store_owner: ExpressionStoreOwnerId,
    resolver: Resolver<'db>,
    edition: Edition,
    body: Body<'db>,
    cur: Block,
    scopes: Vec<Scope>,
    /// Scope that receives the temporaries of the current expression.
    temp_scope: usize,
    targets: Vec<Target<'db>>,
    bindings: HashMap<BindingId, Local>,
    /// During a guard, a by-value binding still denotes the matched expression.
    alias: HashMap<BindingId, Pl<'db>>,
    /// Temporaries whose life is extended by `let x = &…`.
    extended: HashMap<ExprId, usize>,
    /// Scope of the `super let`s of an expression extended by a `let`.
    supers: HashMap<PatId, usize>,
    or_choice: HashMap<PatId, PatId>,
    resume: Option<Block>,
    /// In an `async` body: the register of the `Context`.
    context: Option<Local>,
    /// Registers whose scope ended before the entry of a block, for `coroutine::split`.
    dead: Vec<(Block, Local)>,
    /// Expression being translated.
    here: At,
}

impl<'a, 'db: 'a> Lower<'a, 'db> {
    /// Ready to read this body, and its root expression.
    fn of(db: &'db dyn HirDatabase, owner: InferBodyId<'db>) -> (Self, ExprId) {
        let (store, root_expr) = owner.store_and_root_expr(db);
        let krate = owner.module(db).krate(db);
        let env = ParamEnvAndCrate { param_env: db.trait_environment(owner.generic_def(db)), krate };
        let lw = Lower {
            cx: Cx::new(db, env, true),
            store,
            infer: InferenceResult::of(db, owner),
            owner,
            store_owner: owner.expression_store_owner(db),
            resolver: owner.resolver(db),
            edition: krate.data(db).edition,
            body: Body { locals: vec![], args: 0, blocks: vec![], same: vec![], keep: false },
            cur: 0,
            scopes: vec![Scope::default()],
            temp_scope: 0,
            targets: vec![],
            bindings: HashMap::new(),
            alias: HashMap::new(),
            extended: HashMap::new(),
            supers: HashMap::new(),
            or_choice: HashMap::new(),
            resume: None,
            context: None,
            dead: vec![],
            here: None,
        };
        (lw, root_expr)
    }
}

/// Type of the `async` closure of which `e` is the body.
fn infer_closure<'db>(infer: &InferenceResult<'db>, e: ExprId) -> Ty<'db> {
    infer.expr_ty(ExpressionStore::closure_for_coroutine(e))
}
/// Captured variable, captured part, and where to find it from the first parameter of the body.
type Capture = (BindingId, Vec<Proj>, Vec<Proj>);
/// What a closure or an `async` body captures, in the order of its fields.
#[derive(Clone)]
pub struct Captured {
    pub local: BindingId,
    pub from: Vec<Proj>,
    pub by_ref: bool,
}

pub fn captures(infer: &InferenceResult<'_>, e: ExprId) -> Res<Vec<Captured>> {
    infer.closures_data[&e]
        .min_captures
        .values()
        .flatten()
        .map(|c| Ok(Captured { local: c.captured_local(), from: capture_projs(&c.place)?, by_ref: c.is_by_ref() }))
        .collect()
}
/// Capture of an `async` closure on which a capture of its body depends: its number, itself, and the rest of the path.
type Parent = (usize, Captured, Vec<Proj>);
/// Captures of the body `e` of an `async` closure, and number of its parameters, which come first.
pub fn async_captures(
    store: &ExpressionStore,
    infer: &InferenceResult<'_>,
    e: ExprId,
) -> Res<(usize, Vec<(Captured, Option<Parent>)>)> {
    let closure = ExpressionStore::closure_for_coroutine(e);
    let Expr::Closure { args, .. } = &store[closure] else { bail!("async closure expected") };
    let parents = captures(infer, closure)?;
    let all = captures(infer, e)?;
    if all.len() < args.len() {
        bail!("async closure parameter not captured");
    }
    let all = all
        .into_iter()
        .enumerate()
        .map(|(i, c)| {
            if i < args.len() {
                return Ok((c, None));
            }
            let Some(k) = parents.iter().position(|p| p.local == c.local && c.from.starts_with(&p.from)) else {
                bail!("capture of an async closure not found")
            };
            let rest = c.from[parents[k].from.len()..].to_vec();
            Ok((c, Some((k, parents[k].clone(), rest))))
        })
        .collect::<Res<Vec<_>>>()?;
    Ok((args.len(), all))
}
fn capture_projs(p: &hir_ty::closure_analysis::Place) -> Res<Vec<Proj>> {
    p.projections
        .iter()
        .enumerate()
        .map(|(i, x)| {
            Ok(match x.kind {
                ProjectionKind::Deref => Proj::Deref,
                ProjectionKind::Field { field_idx, variant_idx } => {
                    let is_enum = matches!(p.ty_before_projection(i).kind(), TyKind::Adt(a, _) if a.is_enum());
                    Proj::Field(is_enum.then_some(variant_idx), field_idx)
                }
                _ => bail!("unsupported capture"),
            })
        })
        .collect()
}

/// Scope of the temporaries that live as long as the program.
const STATIC: usize = usize::MAX;

pub fn lower<'db>(db: &'db dyn HirDatabase, root: &Root<'db>) -> Res<Body<'db>> {
    build(db, root, |_, body, _| Ok(body))
}
/// Translates an `async` body to two functions.
pub fn coroutine<'db>(db: &'db dyn HirDatabase, id: InternedCoroutineId<'db>, by_move: bool) -> Res<Coroutine<'db>> {
    build(db, &Root::Coroutine(id, by_move), |cx, body, dead| {
        coroutine::split(cx, id, coroutine::type_of(cx, id, by_move)?, body, dead)
    })
}
fn build<'db, T>(
    db: &'db dyn HirDatabase,
    root: &Root<'db>,
    end: impl FnOnce(&Cx<'db>, Body<'db>, &[(Block, Local)]) -> Res<T>,
) -> Res<T> {
    let owner = match root {
        Root::Item(o) | Root::Inline(o, ..) => *o,
        Root::Closure(c) => c.loc(db).owner,
        Root::Coroutine(c, _) => c.loc(db).owner,
    };
    let (mut lw, root_expr) = Lower::of(db, owner);
    let store = lw.store;
    if lw.infer.has_type_mismatches() {
        lw.body.same = lw
            .infer
            .diagnostics()
            .iter()
            .filter_map(|d| match d {
                InferenceDiagnostic::TypeMismatch { expected, found, .. } => Some((expected.as_ref(), found.as_ref())),
                _ => None,
            })
            .collect();
        if lw.body.same.is_empty() {
            bail!("inconsistent types");
        }
    }
    // A macro that is not found in an isolated call would disappear without leaving a trace.
    if let Some(m) = crate::front::find::unresolved_macros(db, owner).find(|m| m != "vec") {
        bail!("macro {m}! not found");
    }
    lw.block();
    let ret = |lw: &Lower<'_, 'db>, e| {
        lw.cx.norm(lw.infer.type_of_expr_with_adjust(e).unwrap_or_else(|| lw.infer.expr_ty(e)))
    };
    match root {
        Root::Inline(_, e, raw) => {
            let t = if *raw { lw.ty(*e) } else { ret(&lw, *e) };
            lw.local(t);
            lw.extend(*e, STATIC);
            lw.function_with(*e, if *raw { &[] } else { lw.adj(*e) })?;
        }
        Root::Closure(c) => {
            let e = c.loc(db).expr;
            let Expr::Closure { args, body, .. } = &store[e] else { bail!("closure expected") };
            let cty = lw.infer.expr_ty(e);
            let TyKind::Closure(_, substs) = cty.kind() else { bail!("closure type expected") };
            let kind = substs.as_closure().kind();
            let t = ret(&lw, *body);
            lw.local(t);
            let by_ref = kind != ClosureKind::FnOnce;
            let this = lw.local(if by_ref { lw.cx.mk_ref(cty) } else { cty });
            let sig = lw.infer.closures_data[&e].liberated_sig.get();
            let params: Vec<_> = args.iter().copied().zip(sig.inputs().iter().copied()).collect();
            let params = params.into_iter().map(|(p, t)| (p, lw.cx.norm(t))).collect::<Vec<_>>();
            lw.schedule(this, 0);
            lw.params(&params)?;
            lw.function(*body)?;
            let caps = lw.captures(e, by_ref)?;
            lw.upvars(e, this, caps)?;
        }
        Root::Coroutine(c, by_move) => {
            let e = c.loc(db).expr;
            // After a reload, this number may no longer denote anything.
            if e.into_raw().into_u32() as usize >= store.exprs().count() {
                bail!("async body is gone");
            }
            let Expr::Closure { body, closure_kind, .. } = &store[e] else { bail!("async body expected") };
            if !matches!(
                closure_kind,
                hir_def::hir::ClosureKind::Coroutine { kind: hir_def::hir::CoroutineKind::Async, .. }
            ) {
                bail!("generators are not supported");
            }
            let TyKind::Coroutine(_, a) = coroutine::type_of(&lw.cx, *c, *by_move)?.kind() else {
                bail!("future type expected")
            };
            let a = a.as_coroutine();
            let (ret, this) = (lw.cx.norm(a.return_ty()), lw.cx.norm(a.tupled_upvars_ty()));
            lw.local(ret);
            let this = lw.local(this);
            // The same `Context` for the whole body would not be right: each resumption gives its own.
            let Some(poll) = lw.cx.it().lang_items().FuturePoll else { bail!("Future::poll not found") };
            let context = lw
                .cx
                .open(
                    db.callable_item_signature(CallableDefId::FunctionId(poll)).instantiate_identity().skip_norm_wip(),
                )
                .inputs()[1];
            lw.context = Some(lw.local(context));
            lw.end_params();
            lw.schedule(this, 0);
            lw.function(*body)?;
            // A closure that is used only once already gives everything to its body.
            let shared = *by_move
                && matches!(infer_closure(lw.infer, e).kind(), TyKind::CoroutineClosure(_, a) if a.as_coroutine_closure().kind() != ClosureKind::FnOnce);
            let caps = if shared { lw.moved_captures(e)? } else { lw.captures(e, false)? };
            lw.upvars(e, this, caps)?;
        }
        Root::Item(o) => {
            let mut params = vec![];
            let mut self_param = None;
            let mut out = None;
            if let (Some(f), InferBodyId::DefWithBodyId(id)) = (o.as_function(), *o) {
                let sig = lw.cx.open(
                    db.callable_item_signature(CallableDefId::FunctionId(f)).instantiate_identity().skip_norm_wip(),
                );
                let b = HirBody::of(db, id);
                let mut tys = sig.inputs().iter().map(|t| lw.cx.norm(*t)).collect::<Vec<_>>().into_iter();
                self_param = b.self_param.as_ref().and_then(|p| Some((p.formal, tys.next()?)));
                params = b.params.iter().map(|p| p.formal).zip(tys).collect();
                out = Some(lw.cx.norm(sig.output()));
            }
            let t = out.unwrap_or_else(|| ret(&lw, root_expr));
            lw.local(t);
            if let Some((b, t)) = self_param {
                let l = lw.local(t);
                lw.bindings.insert(b, l);
                lw.schedule(l, 0);
            }
            lw.params(&params)?;
            // The extended temporaries of a constant or a static never die.
            if o.as_function().is_none() {
                lw.extend(root_expr, STATIC);
            }
            lw.function(root_expr)?;
        }
    }
    let mut body = lw.body;
    body.verify("translation", false);
    elaborate::run(&lw.cx, &mut body)?;
    body.verify("elaboration", false);
    end(&lw.cx, body, &lw.dead)
}

impl<'a, 'db> Lower<'a, 'db> {
    // ----- registers, blocks, scopes -----
    fn local(&mut self, ty: Ty<'db>) -> Local {
        self.body.locals.push(ty);
        self.body.locals.len() as Local - 1
    }
    fn block(&mut self) -> Block {
        self.body.blocks.push(Bb { stmts: vec![], term: Term::Unreachable });
        self.body.blocks.len() as Block - 1
    }
    fn end(&mut self, term: Term<'db>, next: Block) {
        self.body.blocks[self.cur as usize].term = term;
        self.cur = next;
    }
    /// Ends the block and continues in an unreachable block.
    fn diverge(&mut self, term: Term<'db>) {
        let b = self.block();
        self.end(term, b);
    }
    fn set(&mut self, dest: impl Into<Place>, rv: Rvalue<'db>) {
        self.body.blocks[self.cur as usize].stmts.push(Stmt { dest: dest.into(), rv });
    }
    fn pl(&self, l: Local) -> Pl<'db> {
        Pl { p: l.into(), ty: self.body.locals[l as usize] }
    }

    fn schedule(&mut self, l: Local, scope: usize) {
        if scope == STATIC || !self.cx.needs_drop(self.body.locals[l as usize]) {
            return;
        }
        self.scopes[scope].drops.push((l, None));
        // The inner scopes must now unwind to this drop.
        for s in &mut self.scopes[scope + 1..] {
            for d in &mut s.drops {
                d.1 = None;
            }
        }
    }
    /// Unwind block that drops everything that is alive.
    fn unwind(&mut self) -> Option<Block> {
        let n = self.scopes.len();
        let k = self.scopes[n - 1].drops.len();
        self.unwind_at(n - 1, k)
    }
    /// Same, keeping only the first `keep` drops of the scope `scope`.
    fn unwind_at(&mut self, scope: usize, keep: usize) -> Option<Block> {
        let mut next = None;
        for s in 0..=scope {
            let n = if s == scope { keep } else { self.scopes[s].drops.len() };
            for i in 0..n {
                let (l, cached) = self.scopes[s].drops[i];
                next = Some(match cached {
                    Some(b) => b,
                    None => {
                        let target = match next {
                            Some(b) => b,
                            None => self.resume_block(),
                        };
                        let b = self.block();
                        self.body.blocks[b as usize].term = Term::Drop { place: l.into(), target, unwind: None };
                        // The rest of the cleanup only concerns the wider scopes.
                        if self.context.is_some() {
                            self.dead.push((target, l));
                        }
                        self.scopes[s].drops[i].1 = Some(b);
                        b
                    }
                });
            }
        }
        next
    }
    fn resume_block(&mut self) -> Block {
        if let Some(b) = self.resume {
            return b;
        }
        let b = self.block();
        self.body.blocks[b as usize].term = Term::Resume;
        self.resume = Some(b);
        b
    }
    fn emit_drops(&mut self, scope: usize) {
        for i in (0..self.scopes[scope].drops.len()).rev() {
            let l = self.scopes[scope].drops[i].0;
            let unwind = self.unwind_at(scope, i);
            let target = self.block();
            self.end(Term::Drop { place: l.into(), target, unwind }, target);
            if self.context.is_some() {
                self.dead.push((target, l));
            }
        }
    }
    fn push(&mut self) -> usize {
        self.scopes.push(Scope::default());
        self.scopes.len() - 1
    }
    fn pop(&mut self) {
        let s = self.scopes.len() - 1;
        self.emit_drops(s);
        self.scopes.pop();
    }
    /// Leaves the scopes `depth..` towards `to`, without closing them for the rest of the translation.
    fn exit(&mut self, depth: usize, to: Block) {
        for s in (depth..self.scopes.len()).rev() {
            self.emit_drops(s);
        }
        self.diverge(Term::Goto(to));
    }
    /// Evaluates `f` with its own scope for temporaries, closed at the end.
    fn temps<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let s = self.push();
        let old = std::mem::replace(&mut self.temp_scope, s);
        let r = f(self)?;
        self.temp_scope = old;
        self.pop();
        Ok(r)
    }

    // ----- types -----
    fn ty(&self, e: ExprId) -> Ty<'db> {
        self.cx.norm(self.infer.expr_ty(e))
    }
    fn ty_adj(&self, e: ExprId) -> Ty<'db> {
        self.cx.norm(self.infer.type_of_expr_with_adjust(e).unwrap_or_else(|| self.infer.expr_ty(e)))
    }
    fn adj(&self, e: ExprId) -> &'a [Adjustment] {
        self.infer.expr_adjustment(e).unwrap_or(&[])
    }
    fn project(&self, b: &Pl<'db>, p: Proj) -> Res<Pl<'db>> {
        Ok(Pl { ty: self.cx.proj_ty(b.ty, &p)?, p: b.p.then(p) })
    }
    fn take(&self, b: &Pl<'db>) -> Operand<'db> {
        if self.cx.is_copy(b.ty) { Operand::Copy(b.p.clone()) } else { Operand::Move(b.p.clone()) }
    }
    fn bits(&self, v: u128, ty: Ty<'db>) -> Operand<'db> {
        Operand::Const(Const::Bits(v), ty)
    }
    fn bool_ty(&self) -> Ty<'db> {
        rustc_type_ir::inherent::Ty::new_bool(self.cx.it())
    }
    fn usize_ty(&self) -> Ty<'db> {
        rustc_type_ir::inherent::Ty::new_usize(self.cx.it())
    }
    fn variant_index(&self, v: VariantId) -> Option<u32> {
        match v {
            VariantId::EnumVariantId(v) => Some(v.index(self.cx.db) as u32),
            _ => None,
        }
    }

    // ----- functions and parameters -----
    /// The registers created so far, except the result, are the parameters. To be called before those of the patterns.
    fn end_params(&mut self) {
        self.body.args = self.body.locals.len() - 1;
    }
    fn params(&mut self, ps: &[(PatId, Ty<'db>)]) -> Res<()> {
        let locals: Vec<_> = ps.iter().map(|(_, t)| self.local(*t)).collect();
        self.end_params();
        for (&(p, _), l) in ps.iter().zip(locals) {
            self.schedule(l, 0);
            match self.simple_binding(p) {
                Some(b) => {
                    self.bindings.insert(b, l);
                }
                None => {
                    let pl = self.pl(l);
                    self.bind(p, &pl)?;
                    self.schedule_bindings(p, 0);
                }
            }
        }
        Ok(())
    }
    fn function(&mut self, e: ExprId) -> Res<()> {
        self.function_with(e, self.adj(e))
    }
    fn function_with(&mut self, e: ExprId, adj: &[Adjustment]) -> Res<()> {
        let ret = self.pl(RET);
        self.temps(|s| s.into_adj(&ret, e, adj))?;
        self.pop();
        self.diverge(Term::Return);
        Ok(())
    }
    /// Replaces, in the body of a closure, the captured variables by the fields of the closure.
    fn upvars(&mut self, e: ExprId, this: Local, caps: Vec<Capture>) -> Res<()> {
        let caps: Vec<(Local, Vec<Proj>, Vec<Proj>)> =
            caps.into_iter().filter_map(|(b, from, to)| Some((*self.bindings.get(&b)?, from, to))).collect();
        let mut err = None;
        // A variable of an enclosing body that rust-analyzer did not capture would have no value.
        let foreign: HashMap<Local, BindingId> = self
            .bindings
            .iter()
            .filter(|(b, l)| !self.owned(**b, e) && !caps.iter().any(|c| c.0 == **l))
            .map(|(b, l)| (*l, *b))
            .collect();
        self.body.places_mut(&mut |p| {
            if let Some(b) = foreign.get(&p.local) {
                err = Some(format!("variable {} used without being captured", self.store[*b].name.as_str()));
            }
        });
        self.body.places_mut(&mut |p| {
            if !caps.iter().any(|c| c.0 == p.local) {
                return;
            }
            match caps.iter().find(|(l, from, _)| *l == p.local && p.proj.starts_with(from)) {
                Some((_, from, to)) => {
                    let rest = p.proj[from.len()..].to_vec();
                    p.local = this;
                    p.proj = to.iter().copied().chain(rest).collect();
                }
                None => err = Some(format!("capture not found for {p:?}")),
            }
        });
        err.map_or(Ok(()), Err)
    }
    /// Is the variable defined in this body?
    fn owned(&self, b: BindingId, e: ExprId) -> bool {
        self.store.binding_owner(b) == Some(e)
    }
    fn captures(&self, e: ExprId, by_ref: bool) -> Res<Vec<Capture>> {
        captures(self.infer, e)?
            .into_iter()
            .enumerate()
            .map(|(i, c)| {
                let mut to = if by_ref { vec![Proj::Deref] } else { vec![] };
                to.push(Proj::Field(None, i as u32));
                if c.by_ref {
                    to.push(Proj::Deref);
                }
                Ok((c.local, c.from, to))
            })
            .collect()
    }
    /// Captures of the body of a consumed `async` closure: its parameters, then everything the closure owned.
    fn moved_captures(&self, e: ExprId) -> Res<Vec<Capture>> {
        let (n, all) = async_captures(self.store, self.infer, e)?;
        all.into_iter()
            .enumerate()
            .map(|(i, (c, parent))| {
                Ok(match parent {
                    None => (c.local, c.from, vec![Proj::Field(None, i as u32)]),
                    Some((k, p, rest)) => {
                        let mut to = vec![Proj::Field(None, (n + k) as u32)];
                        if p.by_ref {
                            to.push(Proj::Deref);
                        }
                        to.extend(rest);
                        (c.local, c.from, to)
                    }
                })
            })
            .collect()
    }
    fn capture_projs(&self, p: &hir_ty::closure_analysis::Place) -> Res<Vec<Proj>> {
        capture_projs(p)
    }

    /// `x.await`. The temporaries of `x` live until the end of the statement, like those of a `match`.
    fn await_expr(&mut self, dest: &Pl<'db>, x: ExprId) -> Res<()> {
        let Some(context) = self.context else { bail!("`.await` outside an async body") };
        let li = self.cx.it().lang_items();
        let (Some(into), Some(poll), Some(ready)) = (li.IntoFutureIntoFuture, li.FuturePoll, li.PollReady) else {
            bail!("Future not found")
        };
        let sig = |s: &Self, f, t: Ty<'db>| {
            let ga = GenericArgs::new_from_slice(&[t.into()]);
            (
                ga,
                s.cx.open(
                    s.cx.db
                        .callable_item_signature(CallableDefId::FunctionId(f))
                        .instantiate(s.cx.it(), ga)
                        .skip_norm_wip(),
                ),
            )
        };
        let arg = self.operand(x)?;
        let (ga, s) = sig(self, into, self.ty_adj(x));
        let depth = self.push();
        let fut = self.temp(s.output());
        self.call(Callee::Fn(into, ga), vec![arg], &fut)?;
        self.schedule(fut.p.local, depth);
        let head = self.block();
        self.end(Term::Goto(head), head);
        let (ga, s) = sig(self, poll, fut.ty);
        let TyKind::Adt(pin, _) = s.inputs()[0].kind() else { bail!("Pin expected") };
        let r = self.temp(self.cx.mk_ref(fut.ty));
        self.set(r.p.clone(), Rvalue::Addr(fut.p.clone()));
        let pinned = self.temp(s.inputs()[0]);
        self.set(
            pinned.p.clone(),
            Rvalue::Aggregate(Some(self.cx.variant(pin.def_id(), None)?), vec![Operand::Copy(r.p)]),
        );
        let out = self.temp(s.output());
        self.call(Callee::Fn(poll, ga), vec![Operand::Copy(pinned.p), Operand::Copy(context.into())], &out)?;
        let which = self.temp(self.usize_ty());
        self.set(which.p.clone(), Rvalue::Variant(out.p.clone()));
        let (yes, no) = (self.block(), self.block());
        let ready = ready.index(self.cx.db) as u32;
        self.end(Term::Switch { op: Operand::Copy(which.p), cases: vec![(ready as u128, yes)], other: no }, no);
        let drop = self.block();
        self.end(Term::Yield { target: head, drop }, drop);
        for s in (0..self.scopes.len()).rev() {
            self.emit_drops(s);
        }
        self.end(Term::Return, yes);
        self.set(dest.p.clone(), Rvalue::Use(Operand::Move(out.p.then(Proj::Field(Some(ready), 0)))));
        self.pop();
        let next = self.block();
        self.end(Term::Goto(next), next);
        self.dead.push((next, fut.p.local));
        if matches!(dest.ty.kind(), TyKind::Never) {
            self.diverge(Term::Unreachable);
        }
        Ok(())
    }

    // ----- expressions into a destination -----
    fn into(&mut self, dest: &Pl<'db>, e: ExprId) -> Res<()> {
        self.into_adj(dest, e, self.adj(e))
    }
    fn into_adj(&mut self, dest: &Pl<'db>, e: ExprId, adj: &[Adjustment]) -> Res<()> {
        let Some((last, rest)) = adj.split_last() else { return self.into_raw(dest, e) };
        match last.kind {
            Adjust::NeverToAny => {
                let t = self.local(self.ty(e));
                let t = self.pl(t);
                self.into_adj(&t, e, rest)?;
                self.diverge(Term::Unreachable);
            }
            Adjust::Deref(_) => {
                let p = self.place_adj(e, adj)?;
                let o = self.take(&p);
                self.set(dest.p.clone(), Rvalue::Use(o));
            }
            Adjust::Borrow(b) => {
                let shared = match b {
                    AutoBorrow::Ref(m) => hir_ty::next_solver::Mutability::from(m).is_not(),
                    AutoBorrow::RawPtr(m) => m.is_not(),
                };
                if shared && rest.is_empty() && self.promotable(e) {
                    self.set(dest.p.clone(), Rvalue::Use(Operand::Const(Const::Promoted(self.owner, e), dest.ty)));
                    return Ok(());
                }
                let p = self.place_adj(e, rest)?;
                self.set(dest.p.clone(), Rvalue::Addr(p.p));
            }
            Adjust::Pointer(c) => {
                let from = self.adjusted_ty(e, rest);
                let t = self.temp(from);
                self.into_adj(&t, e, rest)?;
                let kind = match c {
                    PointerCast::ReifyFnPointer | PointerCast::ClosureFnPointer(_) => Cast::FnPtr,
                    PointerCast::Unsize => Cast::Unsize,
                    PointerCast::UnsafeFnPointer | PointerCast::MutToConstPointer | PointerCast::ArrayToPointer => {
                        Cast::Bits
                    }
                };
                self.set(dest.p.clone(), Rvalue::Cast(kind, Operand::Move(t.p)));
            }
        }
        Ok(())
    }
    fn adjusted_ty(&self, e: ExprId, adj: &[Adjustment]) -> Ty<'db> {
        match adj.last() {
            Some(a) => self.cx.norm(a.target.as_ref()),
            None => self.ty(e),
        }
    }
    fn temp(&mut self, ty: Ty<'db>) -> Pl<'db> {
        let l = self.local(ty);
        self.pl(l)
    }

    /// Evaluates into a temporary dropped at the end of the scope of temporaries.
    fn to_temp(&mut self, e: ExprId, adj: &[Adjustment]) -> Res<Pl<'db>> {
        let t = self.temp(self.adjusted_ty(e, adj));
        self.into_adj(&t, e, adj)?;
        let scope = if adj.is_empty() { self.extended.get(&e).copied() } else { None };
        self.body.keep |= scope == Some(STATIC);
        self.schedule(t.p.local, scope.unwrap_or(self.temp_scope));
        Ok(t)
    }
    /// Value of an expression, frozen at the time of evaluation.
    fn operand(&mut self, e: ExprId) -> Res<Operand<'db>> {
        self.operand_adj(e, self.adj(e))
    }
    fn operand_adj(&mut self, e: ExprId, adj: &[Adjustment]) -> Res<Operand<'db>> {
        if adj.is_empty()
            && let Expr::Literal(l) = &self.store[e]
        {
            return self.literal(l, self.ty(e));
        }
        let ty = self.adjusted_ty(e, adj);
        // An unsized value (`*self` of a `Box<dyn FnOnce>`) stays in its place.
        if self.is_place(e)
            && matches!(ty.kind(), TyKind::Param(_) | TyKind::Dynamic(..))
            && !self.cx.infcx.type_is_sized_modulo_regions(self.cx.env.param_env, ty)
        {
            return Ok(Operand::Move(self.place_adj(e, adj)?.p));
        }
        let t = self.to_temp(e, adj)?;
        Ok(self.take(&t))
    }

    fn into_raw(&mut self, dest: &Pl<'db>, e: ExprId) -> Res<()> {
        let old = self.here.replace(e);
        let r = self.into_expr(dest, e);
        self.here = old;
        r
    }
    fn into_expr(&mut self, dest: &Pl<'db>, e: ExprId) -> Res<()> {
        let store = self.store;
        let d = dest.p.clone();
        match &store[e] {
            Expr::Missing => {
                // rust-analyzer does not find `vec!` in some modules of `alloc`.
                let what = self.missing_macro(e);
                let vec = if what.as_deref() == Some("vec![]")
                    && let TyKind::Adt(a, args) = dest.ty.kind()
                {
                    crate::front::find::inherent(self.cx.db, a.def_id(), "new").map(|f| (f, args))
                } else {
                    None
                };
                let Some((f, args)) = vec else { bail!("missing expression {}", what.unwrap_or_default()) };
                self.call(Callee::Fn(f, GenericArgs::new_from_slice(&args.as_slice()[..1])), vec![], dest)?;
            }
            Expr::Literal(l) => {
                let o = self.literal(l, self.ty(e))?;
                self.set(d, Rvalue::Use(o));
            }
            Expr::Block { statements, tail, label, .. } => self.block_expr(dest, e, statements, *tail, *label)?,
            Expr::Const(x) => self.set(d, Rvalue::Use(Operand::Const(Const::Inline(self.owner, *x), dest.ty))),
            Expr::If { condition, then_branch, else_branch } => {
                self.if_expr(dest, *condition, *then_branch, *else_branch)?;
            }
            Expr::Let { .. } => self.bool_cond(&d, e)?,
            Expr::BinaryOp { op: Some(BinaryOp::LogicOp(_)), .. } if self.has_let(e) => self.bool_cond(&d, e)?,
            Expr::BinaryOp { op: Some(BinaryOp::LogicOp(op)), lhs, rhs } => self.logic(dest, *op, *lhs, *rhs)?,
            Expr::Loop { body, label, .. } => self.loop_expr(dest, *body, *label)?,
            Expr::Break { expr, label } => {
                let i = self.target(*label)?;
                let (dst, depth, exit) = {
                    let t = &self.targets[i];
                    (t.dest.clone(), t.depth, t.exit)
                };
                match expr {
                    Some(x) => self.into(&dst, *x)?,
                    None => self.set(dst.p, Rvalue::Aggregate(None, vec![])),
                }
                self.exit(depth, exit);
            }
            Expr::Continue { label } => {
                let i = self.target(*label)?;
                let (depth, next) = (self.targets[i].depth, self.targets[i].next);
                self.exit(depth, next);
            }
            Expr::Return { expr } => {
                let ret = self.pl(RET);
                match expr {
                    Some(x) => self.into(&ret, *x)?,
                    None => self.set(RET, Rvalue::Aggregate(None, vec![])),
                }
                let b = self.block();
                self.body.blocks[b as usize].term = Term::Return;
                self.exit(0, b);
            }
            Expr::Match { expr, arms } => self.match_expr(dest, *expr, arms)?,
            Expr::Call { callee, args } => self.call_expr(dest, e, *callee, args)?,
            Expr::MethodCall { receiver, args, method_name, .. } => {
                let Some((f, ga)) = self.infer.method_resolution(e) else {
                    bail!("unresolved method {} on {:?}", method_name.as_str(), self.ty(*receiver))
                };
                let mut ops = vec![self.operand(*receiver)?];
                for a in args {
                    ops.push(self.operand(*a)?);
                }
                self.call(Callee::Fn(f, self.cx.norm(ga)), ops, dest)?;
            }
            Expr::RecordLit { fields, spread, .. } => self.record(dest, e, fields, spread)?,
            Expr::Tuple { exprs } | Expr::Array(Array::ElementList { elements: exprs }) => {
                let ops = exprs.iter().map(|x| self.operand(*x)).collect::<Res<Vec<_>>>()?;
                self.set(d, Rvalue::Aggregate(None, ops));
            }
            Expr::Array(Array::Repeat { initializer, .. }) => {
                let o = self.operand(*initializer)?;
                self.set(d, Rvalue::Repeat(o));
            }
            Expr::Ref { expr, mutability, .. } => {
                if mutability.is_shared() && self.adj(*expr).is_empty() && self.promotable(*expr) {
                    self.set(d, Rvalue::Use(Operand::Const(Const::Promoted(self.owner, *expr), dest.ty)));
                    return Ok(());
                }
                let p = self.place(*expr)?;
                self.set(d, Rvalue::Addr(p.p));
            }
            Expr::Cast { expr, .. } => {
                let from = self.ty_adj(*expr);
                let o = self.operand(*expr)?;
                let rv = if self.infer.coercion_casts.contains(expr) {
                    Rvalue::Cast(Cast::Bits, o)
                } else if let (TyKind::Adt(..), Operand::Copy(p) | Operand::Move(p)) = (from.kind(), &o) {
                    Rvalue::Discr(p.clone())
                } else {
                    Rvalue::Cast(Cast::As, o)
                };
                self.set(d, rv);
            }
            Expr::UnaryOp { expr, op: op @ (UnaryOp::Not | UnaryOp::Neg) } => self.unary(dest, e, *expr, *op)?,
            Expr::BinaryOp { lhs, rhs, op: Some(op) } => self.binary(dest, e, *lhs, *rhs, *op)?,
            Expr::Assignment { target, value } => {
                self.assignment(*target, *value)?;
                self.set(d, Rvalue::Aggregate(None, vec![]));
            }
            Expr::Closure { .. } => self.closure_value(dest, e)?,
            Expr::Await { expr } => self.await_expr(dest, *expr)?,
            Expr::OffsetOf(o) => self.offset_of(dest, o),
            Expr::Path(_) if !self.is_place(e) => self.path_value(dest, e)?,
            Expr::Path(_) | Expr::Field { .. } | Expr::Index { .. } | Expr::UnaryOp { op: UnaryOp::Deref, .. } => {
                let p = self.place_raw(e)?;
                let o = self.take(&p);
                self.set(d, Rvalue::Use(o));
            }
            // Optimization barrier: a text without instructions only changes what rustc assumes.
            Expr::InlineAsm(a)
                if self.empty_asm(e)
                    && a.operands
                        .iter()
                        .all(|(_, o)| matches!(o, AsmOperand::In { .. } | AsmOperand::InOut { .. })) =>
            {
                for (_, o) in &a.operands {
                    if let AsmOperand::In { expr, .. } = o {
                        self.to_temp(*expr, self.adj(*expr))?;
                    }
                }
            }
            Expr::InlineAsm(a)
                if matches!(self.asm_text(e).as_deref(), Some([t]) if t.trim() == "lock not qword ptr [{0}]")
                    && let [(None, AsmOperand::In { expr, .. })] = &a.operands[..] =>
            {
                self.lock_not(*expr)?;
            }
            other => bail!("unsupported expression: {}", format!("{other:?}").chars().take(60).collect::<String>()),
        }
        Ok(())
    }
    fn if_expr(
        &mut self,
        dest: &Pl<'db>,
        condition: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    ) -> Res<()> {
        let (no, end) = (self.block(), self.block());
        let depth = self.push();
        self.cond(condition, depth, no)?;
        self.temps(|s| s.into(dest, then_branch))?;
        self.pop();
        self.end(Term::Goto(end), no);
        match else_branch {
            Some(b) => self.temps(|s| s.into(dest, b))?,
            None => self.set(dest.p.clone(), Rvalue::Aggregate(None, vec![])),
        }
        self.end(Term::Goto(end), end);
        Ok(())
    }
    /// `&&` or `||`: the right side is only evaluated if the left one does not decide.
    fn logic(&mut self, dest: &Pl<'db>, op: LogicOp, lhs: ExprId, rhs: ExprId) -> Res<()> {
        let (more, end) = (self.block(), self.block());
        self.temps(|s| s.into(dest, lhs))?;
        let (cases, other) = match op {
            LogicOp::And => (vec![(0, end)], more),
            LogicOp::Or => (vec![(0, more)], end),
        };
        self.end(Term::Switch { op: Operand::Copy(dest.p.clone()), cases, other }, more);
        self.temps(|s| s.into(dest, rhs))?;
        self.end(Term::Goto(end), end);
        Ok(())
    }
    fn loop_expr(&mut self, dest: &Pl<'db>, body: ExprId, label: Option<LabelId>) -> Res<()> {
        let (head, exit) = (self.block(), self.block());
        self.end(Term::Goto(head), head);
        self.targets.push(Target {
            label,
            is_loop: true,
            dest: dest.clone(),
            depth: self.scopes.len(),
            exit,
            next: head,
        });
        let u = self.temp(self.cx.unit());
        self.temps(|s| s.into(&u, body))?;
        self.targets.pop();
        self.end(Term::Goto(head), exit);
        Ok(())
    }
    fn match_expr(&mut self, dest: &Pl<'db>, expr: ExprId, arms: &[hir_def::hir::MatchArm]) -> Res<()> {
        let scrut = self.place(expr)?;
        let end = self.block();
        for arm in arms {
            let depth = self.push();
            let next_arm = self.block();
            let body = self.block();
            let alts = self.alternatives(arm.pat)?;
            let n = alts.len();
            for (i, alt) in alts.into_iter().enumerate() {
                self.or_choice.extend(alt);
                let next = if i + 1 == n { next_arm } else { self.block() };
                self.test(arm.pat, &scrut, next, expr)?;
                if let Some(g) = arm.guard {
                    // The guard may contain a `match` with its own guards: ours come back after it.
                    let outer = self.alias.clone();
                    self.guard_aliases(arm.pat, &scrut)?;
                    self.cond(g, depth, next)?;
                    self.alias = outer;
                    if n > 1 && !self.scopes[depth].drops.is_empty() {
                        bail!("guard with drops on an or-pattern");
                    }
                }
                self.bind(arm.pat, &scrut)?;
                self.end(Term::Goto(body), next);
            }
            self.cur = body;
            self.schedule_bindings(arm.pat, depth);
            self.temps(|s| s.into(dest, arm.expr))?;
            self.pop();
            self.end(Term::Goto(end), next_arm);
        }
        self.end(Term::Unreachable, end);
        Ok(())
    }
    fn call_expr(&mut self, dest: &Pl<'db>, e: ExprId, callee: ExprId, args: &[ExprId]) -> Res<()> {
        if let Some((f, ga)) = self.infer.method_resolution(e) {
            // `f(x, y)` on a closure: `Fn::call(&f, (x, y))`.
            let this = self.operand(callee)?;
            let (mut ops, mut tys) = (vec![], vec![]);
            for a in args {
                ops.push(self.operand(*a)?);
                tys.push(self.ty_adj(*a));
            }
            let tuple = self.temp(self.cx.mk_tuple(&tys));
            self.set(tuple.p.clone(), Rvalue::Aggregate(None, ops));
            return self.call(Callee::Fn(f, self.cx.norm(ga)), vec![this, Operand::Move(tuple.p)], dest);
        }
        let fty = self.ty_adj(callee);
        match fty.kind() {
            TyKind::FnDef(def, ga) => {
                // `_mm_slli_si128(a, 2)`: the 2 is a generic parameter, already in `ga`.
                let sig = if let CallableDefId::FunctionId(f) = def.0 {
                    Some((f, hir_def::signatures::FunctionSignature::of(self.cx.db, f)))
                } else {
                    None
                };
                let consts = sig
                    .filter(|(_, s)| args.len() > s.params.len() && !s.is_varargs())
                    .and_then(|(f, s)| s.legacy_const_generics_indices(self.cx.db, f))
                    .unwrap_or_default();
                let ops = args
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !consts.contains(&(*i as u32)))
                    .map(|(_, a)| self.operand(*a))
                    .collect::<Res<Vec<_>>>()?;
                match def.0 {
                    CallableDefId::FunctionId(f) => self.call(Callee::Fn(f, ga), ops, dest)?,
                    CallableDefId::StructId(s) => self.set(dest.p.clone(), Rvalue::Aggregate(Some(s.into()), ops)),
                    CallableDefId::EnumVariantId(v) => self.set(dest.p.clone(), Rvalue::Aggregate(Some(v.into()), ops)),
                }
            }
            TyKind::FnPtr(..) => {
                let f = self.operand(callee)?;
                let ops = args.iter().map(|a| self.operand(*a)).collect::<Res<Vec<_>>>()?;
                self.call(Callee::Ptr(f), ops, dest)?;
            }
            k => bail!("call of {k:?}"),
        }
        Ok(())
    }
    /// `S { a, b, ..base }`, union included.
    fn record(
        &mut self,
        dest: &Pl<'db>,
        e: ExprId,
        fields: &[hir_def::hir::RecordLitField],
        spread: &RecordSpread,
    ) -> Res<()> {
        let Some(v) = self.infer.variant_resolution_for_expr(e) else { bail!("unresolved struct") };
        let vf = v.fields(self.cx.db);
        let mut ops: Vec<Option<Operand<'db>>> = vec![None; vf.fields().len()];
        for f in fields {
            let Some(i) = vf.field(&f.name) else { bail!("unknown field") };
            ops[u32::from(i.into_raw()) as usize] = Some(self.operand(f.expr)?);
        }
        if let VariantId::UnionId(_) = v {
            let Some((i, Some(o))) = ops.into_iter().enumerate().find(|(_, o)| o.is_some()) else {
                bail!("empty union")
            };
            self.set(dest.p.clone(), Rvalue::Union(i as u32, o));
            return Ok(());
        }
        match spread {
            RecordSpread::Expr(b) => {
                let base = self.place(*b)?;
                for (i, o) in ops.iter_mut().enumerate().filter(|(_, o)| o.is_none()) {
                    let f = self.project(&base, Proj::Field(None, i as u32))?;
                    *o = Some(self.take(&f));
                }
            }
            RecordSpread::None => {}
            RecordSpread::FieldDefaults => bail!("default field values"),
        }
        let Some(ops) = ops.into_iter().collect::<Option<Vec<_>>>() else { bail!("missing field") };
        self.set(dest.p.clone(), Rvalue::Aggregate(Some(v), ops));
        Ok(())
    }
    /// `!x` or `-x`.
    fn unary(&mut self, dest: &Pl<'db>, e: ExprId, expr: ExprId, op: UnaryOp) -> Res<()> {
        let scalar = self.ty(expr).is_scalar();
        if let (false, Some((f, ga))) = (scalar, self.infer.method_resolution(e)) {
            let o = self.operand(expr)?;
            return self.call(Callee::Fn(f, self.cx.norm(ga)), vec![o], dest);
        }
        let o = self.operand_adj(expr, &[])?;
        if op == UnaryOp::Neg
            && let TyKind::Int(i) = self.ty(expr).kind()
            && !matches!(o, Operand::Const(..))
        {
            let bits = i.bit_width().unwrap_or(64);
            let b = self.temp(self.bool_ty());
            let min = self.bits(1u128 << (bits - 1), self.ty(expr));
            self.set(b.p.clone(), Rvalue::Bin(Bin::Eq, o.clone(), min));
            self.assert(Operand::Copy(b.p), false, Check::NegOverflow);
        }
        self.set(dest.p.clone(), Rvalue::Un(if op == UnaryOp::Not { Un::Not } else { Un::Neg }, o));
        Ok(())
    }
    /// Value of a closure: its captures.
    fn closure_value(&mut self, dest: &Pl<'db>, e: ExprId) -> Res<()> {
        let mut ops = vec![];
        for c in self.infer.closures_data[&e].min_captures.values().flatten() {
            let base = match c.place.base {
                PlaceBase::Local(b) | PlaceBase::Upvar { var_id: b, .. } => self.binding(b),
                _ => bail!("non-local capture"),
            };
            let mut p = base;
            for x in self.capture_projs(&c.place)? {
                p = self.project(&p, x)?;
            }
            ops.push(match c.info.capture_kind {
                UpvarCapture::ByRef(_) => {
                    let t = self.temp(self.cx.norm(c.captured_ty(self.cx.db)));
                    self.set(t.p.clone(), Rvalue::Addr(p.p));
                    Operand::Copy(t.p)
                }
                _ => self.take(&p),
            });
        }
        self.set(dest.p.clone(), Rvalue::Aggregate(None, ops));
        Ok(())
    }
    fn offset_of(&mut self, dest: &Pl<'db>, o: &hir_def::hir::OffsetOf) {
        let generics = std::cell::OnceCell::new();
        let def = self.owner.generic_def(self.cx.db);
        let t = hir_ty::TyLoweringContext::new(
            self.cx.db,
            &self.owner.resolver(self.cx.db),
            self.owner.store_and_root_expr(self.cx.db).0,
            self.store_owner,
            def,
            &generics,
            hir_ty::LifetimeElisionKind::Infer,
            hir_ty::LifetimeLoweringMode::LateParam,
        )
        .lower_ty(o.container);
        let t = self.cx.norm(t);
        self.set(
            dest.p.clone(),
            Rvalue::Use(Operand::Const(
                Const::Offset(t, o.fields.iter().map(|n| n.as_str().to_owned()).collect()),
                dest.ty,
            )),
        );
    }
    /// Memory barrier of `event-listener`: `lock not` on the address given by `expr`.
    fn lock_not(&mut self, expr: ExprId) -> Res<()> {
        let p = self.to_temp(expr, self.adj(expr))?;
        let TyKind::RawPtr(t, _) = p.ty.kind() else { bail!("address of a `lock not`: {:?}", p.ty) };
        if self.cx.size(t)? != 8 {
            bail!("`lock not` on {t:?}");
        }
        let Some(xor) =
            crate::front::find::function(self.cx.db, base_db::LangCrateOrigin::Core, &["sync", "atomic", "atomic_xor"])
        else {
            bail!("atomic_xor not found")
        };
        let Some(hir_def::ModuleDefId::AdtId(order)) =
            crate::front::find::type_of(self.cx.db, base_db::LangCrateOrigin::Core, &["sync", "atomic", "Ordering"])
        else {
            bail!("Ordering not found")
        };
        let seq = self.temp(Ty::new_adt(self.cx.it(), order, GenericArgs::empty()));
        self.set(seq.p.clone(), Rvalue::Aggregate(Some(self.cx.variant(order, Some(4))?), vec![]));
        let old = self.temp(t);
        let all = Operand::Const(Const::Bits(u64::MAX as u128), t);
        self.call(
            Callee::Fn(xor, GenericArgs::new_from_slice(&[t.into(), t.into()])),
            vec![Operand::Copy(p.p), all, Operand::Copy(seq.p)],
            &old,
        )?;
        Ok(())
    }

    fn call(&mut self, func: Callee<'db>, args: Vec<Operand<'db>>, dest: &Pl<'db>) -> Res<()> {
        let unwind = self.unwind();
        let target = self.block();
        self.end(Term::Call { func, args, dest: dest.p.clone(), target, unwind, at: self.here }, target);
        if matches!(dest.ty.kind(), TyKind::Never) {
            self.diverge(Term::Unreachable);
        }
        Ok(())
    }
    fn assert(&mut self, cond: Operand<'db>, expected: bool, check: Check) {
        let unwind = self.unwind();
        let target = self.block();
        self.end(Term::Assert { cond, expected, check, target, unwind, at: self.here }, target);
    }
    fn target(&self, label: Option<LabelId>) -> Res<usize> {
        self.targets
            .iter()
            .rposition(|t| match label {
                Some(l) => t.label == Some(l),
                None => t.is_loop,
            })
            .ok_or_else(|| "unknown label".into())
    }

    /// Lines of text of an `asm!`.
    fn asm_text(&self, e: ExprId) -> Option<Vec<String>> {
        let src = self.owner.source_map(self.cx.db)?.expr_syntax(e).ok()?;
        let ast::Expr::AsmExpr(asm) =
            ast::Expr::cast(src.value.syntax_node_ptr().to_node(&src.file_id.parse_or_expand(self.cx.db)))?
        else {
            return None;
        };
        asm.template()
            .map(|t| match t {
                ast::Expr::Literal(l) => match l.kind() {
                    ast::LiteralKind::String(s) => Some(s.value().ok()?.into_owned()),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }
    /// `asm!` whose text is empty or commented out.
    fn empty_asm(&self, e: ExprId) -> bool {
        self.asm_text(e).is_some_and(|t| {
            t.iter().flat_map(|t| t.lines()).all(|l| {
                let l = l.trim();
                l.is_empty() || l.starts_with('#') || l.starts_with("/*") && l.find("*/") == Some(l.len() - 2)
            })
        })
    }
    /// Text of the unresolved macro call at the origin of a missing expression.
    fn missing_macro(&self, e: ExprId) -> Option<String> {
        let src = self.owner.source_map(self.cx.db)?.expr_syntax(e).ok()?;
        let root = src.file_id.parse_or_expand(self.cx.db);
        Some(src.value.syntax_node_ptr().to_node(&root).text().to_string())
    }
    fn literal(&self, l: &Literal, ty: Ty<'db>) -> Res<Operand<'db>> {
        let c = match l {
            Literal::String(s) => Const::Str(s.as_str().as_bytes().into()),
            Literal::ByteString(b) => Const::Str(b.clone()),
            Literal::CString(b) => {
                let mut v = b.to_vec();
                if v.last() != Some(&0) {
                    v.push(0);
                }
                Const::Str(v.into())
            }
            Literal::Char(c) => Const::Bits(*c as u128),
            Literal::Bool(b) => Const::Bits(*b as u128),
            Literal::Int(..) | Literal::Uint(..) if matches!(ty.kind(), TyKind::Float(_)) => {
                let v = match l {
                    Literal::Int(i, _) => i.to_string(),
                    Literal::Uint(u, _) => u.to_string(),
                    _ => unreachable!(),
                };
                Const::Bits(float_bits(&v, ty)?)
            }
            Literal::Int(i, _) => Const::Bits(*i as u128),
            Literal::Uint(u, _) => Const::Bits(*u),
            Literal::Float(f, _) => Const::Bits(float_bits(&f.to_string(), ty)?),
        };
        Ok(Operand::Const(c, ty))
    }

    // ----- operators -----
    fn arith(op: ArithOp) -> Bin {
        match op {
            ArithOp::Add => Bin::Add,
            ArithOp::Sub => Bin::Sub,
            ArithOp::Mul => Bin::Mul,
            ArithOp::Div => Bin::Div,
            ArithOp::Rem => Bin::Rem,
            ArithOp::Shl => Bin::Shl,
            ArithOp::Shr => Bin::Shr,
            ArithOp::BitXor => Bin::Xor,
            ArithOp::BitOr => Bin::Or,
            ArithOp::BitAnd => Bin::And,
        }
    }
    fn binary(&mut self, dest: &Pl<'db>, e: ExprId, lhs: ExprId, rhs: ExprId, op: BinaryOp) -> Res<()> {
        let (lt, rt) = (self.ty(lhs), self.ty(rhs));
        let prim = |t: Ty<'db>| {
            matches!(
                t.kind(),
                TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Uint(_)
                    | TyKind::Float(_)
                    | TyKind::RawPtr(..)
                    | TyKind::FnPtr(..)
            )
        };
        let builtin = prim(lt) && prim(rt);
        // `f64::NAN`: rustc computes this division itself, and its NaN is positive. The processor's is negative.
        let zero = |x: ExprId| matches!(&self.store[x], Expr::Literal(Literal::Float(f, _)) if f.to_string().parse() == Ok(0.0f64));
        if let (
            BinaryOp::ArithOp(ArithOp::Div),
            TyKind::Float(_),
            InferBodyId::DefWithBodyId(DefWithBodyId::ConstId(_)),
        ) = (op, lt.kind(), self.owner)
            && zero(lhs)
            && zero(rhs)
        {
            let nan = match self.cx.size(lt)? {
                4 => f32::NAN.to_bits() as u128,
                8 => f64::NAN.to_bits() as u128,
                _ => bail!("NaN of type {lt:?}"),
            };
            self.set(dest.p.clone(), Rvalue::Use(Operand::Const(Const::Bits(nan), lt)));
            return Ok(());
        }
        if !builtin && let Some((f, ga)) = self.infer.method_resolution(e) {
            let ops = vec![self.operand(lhs)?, self.operand(rhs)?];
            self.call(Callee::Fn(f, self.cx.norm(ga)), ops, dest)?;
            if matches!(op, BinaryOp::Assignment { .. }) { /* already returns () */ }
            return Ok(());
        }
        match op {
            BinaryOp::Assignment { op: Some(op) } => {
                // Primitive types: the right operand first.
                let r = self.operand_adj(rhs, &[])?;
                let l = self.place_adj(lhs, &[])?;
                let v = self.arith_op(Self::arith(op), Operand::Copy(l.p.clone()), lt, r, rt)?;
                self.set(l.p, v);
                self.set(dest.p.clone(), Rvalue::Aggregate(None, vec![]));
            }
            BinaryOp::ArithOp(op) => {
                let l = self.operand_adj(lhs, &[])?;
                let r = self.operand_adj(rhs, &[])?;
                let v = self.arith_op(Self::arith(op), l, lt, r, rt)?;
                self.set(dest.p.clone(), v);
            }
            BinaryOp::CmpOp(c) => {
                let l = self.operand_adj(lhs, &[])?;
                let r = self.operand_adj(rhs, &[])?;
                let b = match c {
                    CmpOp::Eq { negated: false } => Bin::Eq,
                    CmpOp::Eq { negated: true } => Bin::Ne,
                    CmpOp::Ord { ordering: Ordering::Less, strict: true } => Bin::Lt,
                    CmpOp::Ord { ordering: Ordering::Less, strict: false } => Bin::Le,
                    CmpOp::Ord { ordering: Ordering::Greater, strict: true } => Bin::Gt,
                    CmpOp::Ord { ordering: Ordering::Greater, strict: false } => Bin::Ge,
                };
                self.set(dest.p.clone(), Rvalue::Bin(b, l, r));
            }
            _ => bail!("unexpected operator"),
        }
        Ok(())
    }
    /// Arithmetic with its explicit checks.
    fn arith_op(&mut self, op: Bin, l: Operand<'db>, lt: Ty<'db>, r: Operand<'db>, rt: Ty<'db>) -> Res<Rvalue<'db>> {
        if !matches!(lt.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
            return Ok(Rvalue::Bin(op, l, r));
        }
        match op {
            Bin::Add | Bin::Sub | Bin::Mul | Bin::Shl | Bin::Shr => {
                let t = self.temp(self.cx.mk_tuple(&[lt, self.bool_ty()]));
                self.set(t.p.clone(), Rvalue::Checked(op, l, r));
                self.assert(Operand::Copy(t.p.then(Proj::Field(None, 1))), false, Check::Overflow(op));
                Ok(Rvalue::Use(Operand::Copy(t.p.then(Proj::Field(None, 0)))))
            }
            Bin::Div | Bin::Rem => {
                let b = self.temp(self.bool_ty());
                self.set(b.p.clone(), Rvalue::Bin(Bin::Eq, r.clone(), self.bits(0, rt)));
                self.assert(
                    Operand::Copy(b.p.clone()),
                    false,
                    if op == Bin::Div { Check::DivZero } else { Check::RemZero },
                );
                if let TyKind::Int(i) = lt.kind() {
                    let bits = i.bit_width().unwrap_or(64);
                    let m = self.temp(self.bool_ty());
                    self.set(b.p.clone(), Rvalue::Bin(Bin::Eq, r.clone(), self.bits(u128::MAX, rt)));
                    self.set(m.p.clone(), Rvalue::Bin(Bin::Eq, l.clone(), self.bits(1u128 << (bits - 1), lt)));
                    self.set(b.p.clone(), Rvalue::Bin(Bin::And, Operand::Copy(b.p.clone()), Operand::Copy(m.p)));
                    self.assert(Operand::Copy(b.p), false, Check::Overflow(op));
                }
                Ok(Rvalue::Bin(op, l, r))
            }
            _ => Ok(Rvalue::Bin(op, l, r)),
        }
    }

    // ----- places -----
    fn is_place(&self, e: ExprId) -> bool {
        match &self.store[e] {
            Expr::Path(_) => matches!(self.resolve(e), Ok(ValueNs::LocalBinding(_) | ValueNs::StaticId(_))),
            Expr::Field { .. } | Expr::Index { .. } | Expr::UnaryOp { op: UnaryOp::Deref, .. } => true,
            _ => false,
        }
    }
    fn place(&mut self, e: ExprId) -> Res<Pl<'db>> {
        self.place_adj(e, self.adj(e))
    }
    fn place_adj(&mut self, e: ExprId, adj: &[Adjustment]) -> Res<Pl<'db>> {
        match adj.split_last() {
            None => self.place_raw(e),
            Some((Adjustment { kind: Adjust::Deref(None), .. }, rest)) => {
                let p = self.place_adj(e, rest)?;
                self.project(&p, Proj::Deref)
            }
            Some((Adjustment { kind: Adjust::Deref(Some(o)), target }, rest)) => {
                let p = self.place_adj(e, rest)?;
                let target = self.cx.norm(target.as_ref());
                self.overloaded_deref(&p, target, o.0.is_mut())
            }
            _ => self.to_temp(e, adj),
        }
    }
    fn overloaded_deref(&mut self, p: &Pl<'db>, target: Ty<'db>, mutable: bool) -> Res<Pl<'db>> {
        let li = self.cx.it().lang_items();
        let Some(f) = (if mutable { li.DerefMut_deref_mut } else { li.Deref_deref }) else { bail!("Deref not found") };
        let r = self.temp(self.cx.mk_ref(p.ty));
        self.set(r.p.clone(), Rvalue::Addr(p.p.clone()));
        let out = self.temp(self.cx.mk_ref(target));
        self.call(Callee::Fn(f, GenericArgs::new_from_slice(&[p.ty.into()])), vec![Operand::Copy(r.p)], &out)?;
        Ok(Pl { p: out.p.then(Proj::Deref), ty: target })
    }
    fn binding(&mut self, b: BindingId) -> Pl<'db> {
        if let Some(p) = self.alias.get(&b) {
            return p.clone();
        }
        let l = match self.bindings.get(&b) {
            Some(l) => *l,
            None => {
                let l = self.local(self.cx.norm(self.infer.binding_ty(b)));
                self.bindings.insert(b, l);
                l
            }
        };
        self.pl(l)
    }
    fn place_raw(&mut self, e: ExprId) -> Res<Pl<'db>> {
        let old = self.here.replace(e);
        let r = self.place_expr(e);
        self.here = old;
        r
    }
    fn place_expr(&mut self, e: ExprId) -> Res<Pl<'db>> {
        match &self.store[e] {
            Expr::Path(_) => match self.resolve(e)? {
                ValueNs::LocalBinding(b) => Ok(self.binding(b)),
                ValueNs::StaticId(s) => {
                    let ty = self.ty(e);
                    let t = self.temp(self.cx.mk_ptr(ty));
                    self.set(t.p.clone(), Rvalue::Use(Operand::Const(Const::Static(s), t.ty)));
                    Ok(Pl { p: t.p.then(Proj::Deref), ty })
                }
                _ => self.to_temp(e, &[]),
            },
            Expr::UnaryOp { expr, op: UnaryOp::Deref } => {
                let t = self.ty_adj(*expr);
                if (t.is_ref() || t.is_raw_ptr() || t.is_box())
                    && (self.infer.method_resolution(e).is_none() || self.ty(*expr).builtin_deref(true).is_some())
                {
                    let p = self.place_adj(
                        *expr,
                        if self.ty(*expr).builtin_deref(true).is_some() { &[] } else { self.adj(*expr) },
                    )?;
                    return self.project(&p, Proj::Deref);
                }
                let mutable = matches!(self.infer.method_resolution(e), Some((f, _)) if Some(f) == self.cx.it().lang_items().DerefMut_deref_mut);
                // The adjustment of the operand is the borrow made by `deref`: start from the bare place.
                let p = self.place_adj(*expr, &[])?;
                let target = self.ty(e);
                self.overloaded_deref(&p, target, mutable)
            }
            Expr::Field { expr, .. } => {
                let b = self.place(*expr)?;
                let i = match self.infer.field_resolution(e) {
                    Some(either::Either::Left(f)) => u32::from(f.local_id.into_raw()),
                    Some(either::Either::Right(t)) => t.index,
                    None => bail!("unresolved field"),
                };
                self.project(&b, Proj::Field(None, i))
            }
            Expr::Index { base, index } => {
                let adj = self.adj(*base);
                let bare = self.ty_adj(*base).strip_reference();
                let is_usize = self.ty_adj(*index).is_usize();
                if !(is_usize && matches!(bare.kind(), TyKind::Array(..) | TyKind::Slice(_))) {
                    let Some((f, ga)) = self.infer.method_resolution(e) else { bail!("unresolved indexing") };
                    let ops = vec![self.operand(*base)?, self.operand(*index)?];
                    let ty = self.ty(e);
                    let out = self.temp(self.cx.mk_ref(ty));
                    self.call(Callee::Fn(f, self.cx.norm(ga)), ops, &out)?;
                    return Ok(Pl { p: out.p.then(Proj::Deref), ty });
                }
                // The last adjustment is the borrow for `Index::index`, useless here.
                let adj = if matches!(self.adjusted_ty(*base, adj).kind(), TyKind::Ref(..))
                    && matches!(adj.last(), Some(Adjustment { kind: Adjust::Borrow(_), .. }))
                {
                    &adj[..adj.len() - 1]
                } else {
                    adj
                };
                let b = self.place_adj(*base, adj)?;
                let i = self.temp(self.usize_ty());
                self.into(&i, *index)?;
                let (n, ok) = (self.temp(self.usize_ty()), self.temp(self.bool_ty()));
                self.set(n.p.clone(), Rvalue::Len(b.p.clone()));
                self.set(ok.p.clone(), Rvalue::Bin(Bin::Lt, Operand::Copy(i.p.clone()), Operand::Copy(n.p.clone())));
                self.assert(Operand::Copy(ok.p), true, Check::Bounds(i.p.local, n.p.local));
                self.project(&b, Proj::Index(i.p.local))
            }
            _ => self.to_temp(e, &[]),
        }
    }

    // ----- paths -----
    /// What this expression sees, including the items of the blocks around it.
    fn resolver_at(&self, e: ExprId) -> Resolver<'db> {
        let mut r = self.resolver.clone();
        let _ = r.update_to_inner_scope(self.cx.db, self.store_owner, e);
        r
    }
    fn resolve(&self, e: ExprId) -> Res<ValueNs> {
        let Expr::Path(p) = &self.store[e] else { bail!("path expected") };
        if self.infer.assoc_resolutions_for_expr(e).is_none()
            && let Some(v) = self.infer.variant_resolution_for_expr(e)
        {
            return Ok(match v {
                VariantId::EnumVariantId(v) => ValueNs::EnumVariantId(v),
                VariantId::StructId(s) => ValueNs::StructId(s),
                _ => bail!("union as a value"),
            });
        }
        if let Some((CandidateId::ConstId(c), _)) = self.infer.assoc_resolutions_for_expr(e) {
            return Ok(ValueNs::ConstId(c));
        }
        if let Some((CandidateId::FunctionId(f), _)) = self.infer.assoc_resolutions_for_expr(e) {
            return Ok(ValueNs::FunctionId(f));
        }
        self.resolver_at(e)
            .resolve_path_in_value_ns_fully(self.cx.db, p, self.store.expr_path_hygiene(e))
            .ok_or_else(|| "name not found".into())
    }
    fn const_args(&self, r: Option<(CandidateId, GenericArgs<'db>)>) -> GenericArgs<'db> {
        r.map_or_else(GenericArgs::empty, |r| self.cx.norm(r.1))
    }
    fn path_value(&mut self, dest: &Pl<'db>, e: ExprId) -> Res<()> {
        let ty = self.ty(e);
        let zst = Rvalue::Use(Operand::Const(Const::Zst, ty));
        let rv = match self.resolve(e)? {
            ValueNs::ConstId(c) => Rvalue::Use(Operand::Const(
                Const::Item(c, self.const_args(self.infer.assoc_resolutions_for_expr(e))),
                ty,
            )),
            ValueNs::EnumVariantId(v) if v.fields(self.cx.db).shape == FieldsShape::Unit => {
                Rvalue::Aggregate(Some(v.into()), vec![])
            }
            ValueNs::EnumVariantId(_) | ValueNs::FunctionId(_) | ValueNs::StructId(_) | ValueNs::ImplSelf(_) => zst,
            ValueNs::GenericParam(p) => {
                let _ = p;
                let id = GenericArgs::identity_for_item(self.cx.it(), self.owner.generic_def(self.cx.db).into());
                let Some(c) = id
                    .iter()
                    .filter_map(|a| a.konst())
                    .find(|c| matches!(c.kind(), rustc_type_ir::ConstKind::Param(x) if x.id == p))
                else {
                    bail!("const parameter not found")
                };
                Rvalue::Use(Operand::Const(Const::Param(c), ty))
            }
            ValueNs::LocalBinding(_) | ValueNs::StaticId(_) => bail!("unexpected place"),
        };
        self.set(dest.p.clone(), rv);
        Ok(())
    }

    /// Can `&expr` denote a static rather than a temporary?
    fn promotable(&self, e: ExprId) -> bool {
        self.adj(e).iter().all(|a| matches!(a.kind, Adjust::Borrow(_) | Adjust::Deref(None) | Adjust::Pointer(_)))
            && match &self.store[e] {
                Expr::Literal(_) => true,
                Expr::UnaryOp { expr, op: UnaryOp::Neg | UnaryOp::Not } => {
                    matches!(self.store[*expr], Expr::Literal(_)) && self.ty(*expr).is_scalar()
                }
                Expr::Tuple { exprs } | Expr::Array(Array::ElementList { elements: exprs }) => {
                    exprs.iter().all(|x| self.promotable(*x))
                }
                Expr::Array(Array::Repeat { initializer, .. }) => self.promotable(*initializer),
                Expr::Ref { expr, mutability, .. } => mutability.is_shared() && self.promotable(*expr),
                Expr::RecordLit { fields, spread: RecordSpread::None, .. } => {
                    self.inert(self.ty(e)) && fields.iter().all(|f| self.promotable(f.expr))
                }
                Expr::Call { callee, args } => {
                    self.infer.method_resolution(e).is_none()
                        && args.iter().all(|a| self.promotable(*a))
                        && matches!(self.ty(*callee).kind(), TyKind::FnDef(d, _) if match d.0 { CallableDefId::FunctionId(f) => crate::front::find::is_promotable(self.cx.db, f) && self.promotable_ty(self.ty(e)), _ => self.inert(self.ty(e)) })
                }
                Expr::Field { expr, .. } => self.adj(*expr).is_empty() && self.promotable(*expr),
                Expr::Cast { expr, .. } => {
                    self.ty(*expr).is_scalar() && self.ty(e).is_scalar() && self.promotable(*expr)
                }
                Expr::BinaryOp { op: Some(op), lhs, rhs } => {
                    !matches!(op, BinaryOp::Assignment { .. } | BinaryOp::ArithOp(ArithOp::Div | ArithOp::Rem))
                        && self.ty(*lhs).is_scalar()
                        && self.ty(*rhs).is_scalar()
                        && self.promotable(*lhs)
                        && self.promotable(*rhs)
                }
                Expr::Path(_) => match self.resolve(e) {
                    Ok(ValueNs::EnumVariantId(_) | ValueNs::StructId(_) | ValueNs::FunctionId(_)) => {
                        self.inert(self.ty(e))
                    }
                    Ok(ValueNs::ConstId(c)) => self.promotable_ty(self.ty(e)) || self.inert_const(c, 8),
                    _ => false,
                },
                _ => false,
            }
    }
    /// The value of this constant has nothing to drop and no interior mutability, although its type can: a variant of an
    /// `enum`, beside another one with a `Box`. rustc also reads the value, except in a trait, where another one can replace it.
    fn inert_const(&self, c: ConstId, fuel: u32) -> bool {
        let db = self.cx.db;
        let in_trait = match c.lookup(db).container {
            ItemContainerId::TraitId(_) => true,
            ItemContainerId::ImplId(i) => ImplSignature::of(db, i).target_trait.is_some(),
            _ => false,
        };
        if fuel == 0 || in_trait {
            return false;
        }
        let (body, root) = Lower::of(db, DefWithBodyId::ConstId(c).into());
        body.inert_value(root, fuel - 1)
    }
    fn inert_value(&self, e: ExprId, fuel: u32) -> bool {
        self.promotable_ty(self.ty(e))
            || match &self.store[e] {
                Expr::Block { statements, tail: Some(t), .. } if statements.is_empty() => self.inert_value(*t, fuel),
                Expr::Tuple { exprs } | Expr::Array(Array::ElementList { elements: exprs }) => {
                    exprs.iter().all(|x| self.inert_value(*x, fuel))
                }
                Expr::Array(Array::Repeat { initializer, .. }) => self.inert_value(*initializer, fuel),
                Expr::RecordLit { fields, spread: RecordSpread::None, .. } => {
                    self.inert(self.ty(e)) && fields.iter().all(|f| self.inert_value(f.expr, fuel))
                }
                Expr::Call { callee, args } => {
                    matches!(self.ty(*callee).kind(), TyKind::FnDef(d, _) if !matches!(d.0, CallableDefId::FunctionId(_)))
                        && self.inert(self.ty(e))
                        && args.iter().all(|a| self.inert_value(*a, fuel))
                }
                Expr::Path(_) => match self.resolve(e) {
                    Ok(ValueNs::EnumVariantId(_) | ValueNs::StructId(_)) => self.inert(self.ty(e)),
                    Ok(ValueNs::ConstId(c)) => self.inert_const(c, fuel),
                    _ => false,
                },
                _ => false,
            }
    }
    /// The type by itself has neither drop nor interior mutability. When the value is visible, its fields are judged
    /// one by one: `Cow::Borrowed("a")` has nothing to drop, even if another `Cow` may.
    fn inert(&self, t: Ty<'db>) -> bool {
        let TyKind::Adt(a, _) = t.kind() else { return true };
        match a.def_id() {
            AdtId::UnionId(_) => self.promotable_ty(t),
            d => {
                self.cx.db.destructor(d).is_none()
                    && Some(d) != self.cx.it().lang_items().UnsafeCell.map(AdtId::StructId)
            }
        }
    }
    /// Neither drop nor interior mutability.
    fn promotable_ty(&self, t: Ty<'db>) -> bool {
        !self.cx.needs_drop(t) && self.freeze(t, 8)
    }
    fn freeze(&self, t: Ty<'db>, fuel: u32) -> bool {
        if fuel == 0 {
            return false;
        }
        match t.kind() {
            TyKind::Adt(a, args) => {
                if Some(a.def_id()) == self.cx.it().lang_items().UnsafeCell.map(AdtId::StructId) {
                    return false;
                }
                let vs: Vec<VariantId> = match a.def_id() {
                    AdtId::EnumId(e) => e.enum_variants(self.cx.db).variants.values().map(|v| v.0.into()).collect(),
                    AdtId::StructId(s) => vec![s.into()],
                    AdtId::UnionId(u) => vec![u.into()],
                };
                vs.into_iter()
                    .all(|v| (0..self.cx.field_count(v)).all(|i| self.freeze(self.cx.field_of(v, i, args), fuel - 1)))
            }
            TyKind::Tuple(ts) => ts.iter().all(|t| self.freeze(t, fuel - 1)),
            TyKind::Array(t, _) => self.freeze(t, fuel - 1),
            TyKind::Param(_) | TyKind::Alias(..) => false,
            _ => true,
        }
    }

    // ----- blocks and statements -----
    fn block_expr(
        &mut self,
        dest: &Pl<'db>,
        e: ExprId,
        stmts: &[Statement],
        tail: Option<ExprId>,
        label: Option<LabelId>,
    ) -> Res<()> {
        let exit = label.map(|_| self.block());
        if let Some(exit) = exit {
            self.targets.push(Target {
                label,
                is_loop: false,
                dest: dest.clone(),
                depth: self.scopes.len(),
                exit,
                next: exit,
            });
        }
        let scope = self.push();
        for s in stmts {
            match s {
                Statement::Item(_) => {}
                Statement::Expr { expr, .. } => self.temps(|s| s.to_temp(*expr, s.adj(*expr)).map(|_| ()))?,
                Statement::Let { pat, initializer: None, .. } => self.schedule_bindings(*pat, scope),
                // Neither the variables nor the temporaries of a `super let` die with the block.
                Statement::Let { pat, initializer: Some(init), .. } if self.is_super(*pat) => {
                    let scope = self.supers.get(pat).copied().unwrap_or(self.temp_scope);
                    self.let_stmt(*pat, *init, None, scope)?;
                }
                Statement::Let { pat, initializer: Some(init), else_branch, .. } => {
                    self.temps(|s| s.let_stmt(*pat, *init, *else_branch, scope))?;
                }
            }
        }
        match tail {
            // Since the 2024 edition, the final temporaries die before the variables of the block.
            Some(t) if !self.extended.contains_key(&t) && self.since_2024(e) => self.temps(|s| s.into(dest, t))?,
            Some(t) => self.into(dest, t)?,
            None => {
                if dest.ty.is_unit() {
                    self.set(dest.p.clone(), Rvalue::Aggregate(None, vec![]));
                }
            }
        }
        self.pop();
        if let Some(exit) = exit {
            self.targets.pop();
            self.end(Term::Goto(exit), exit);
        }
        Ok(())
    }
    /// 2024 edition rules for the temporaries of this expression? The edition of the text is what counts: a block
    /// written by a macro follows that of the crate that defines the macro.
    fn since_2024(&self, e: ExprId) -> bool {
        let made = || {
            let src = self.owner.source_map(self.cx.db)?.expr_syntax(e).ok()?;
            src.file_id.macro_file()?;
            Some(
                src.file_id
                    .span_map(self.cx.db)
                    .span_for_range(src.value.syntax_node_ptr().text_range())
                    .ctx
                    .edition(self.cx.db),
            )
        };
        made().unwrap_or(self.edition) >= Edition::Edition2024
    }
    /// `super let`, which rust-analyzer reads as a `let`: variable that it creates for `format_args!`, or macro of
    /// `std` like `pin!`. The parameters of an `async fn` have the same kind of name, but are `mut`.
    fn is_super(&self, p: PatId) -> bool {
        if matches!(&self.store[p], Pat::Bind { id, .. } if self.store[*id].mode == BindingAnnotation::Unannotated && self.store[*id].name.as_str().starts_with("<ra@gennew>"))
        {
            return true;
        }
        let Some(src) = self.owner.source_map(self.cx.db).and_then(|m| m.pat_syntax(p).ok()) else { return false };
        if src.file_id.macro_file().is_none() {
            return false;
        }
        let root = src.file_id.parse_or_expand(self.cx.db);
        src.value
            .syntax_node_ptr()
            .to_node(&root)
            .parent()
            .and_then(ast::LetStmt::cast)
            .is_some_and(|l| l.super_token().is_some())
    }
    fn let_stmt(&mut self, pat: PatId, init: ExprId, else_branch: Option<ExprId>, scope: usize) -> Res<()> {
        self.extend(init, scope);
        if let Some(b) = self.simple_binding(pat) {
            let v = self.binding(b);
            self.into(&v, init)?;
            self.schedule(v.p.local, scope);
            return Ok(());
        }
        if self.binds_by_ref(pat) {
            self.extended.insert(init, scope);
        }
        let v = self.place(init)?;
        let alts = self.alternatives(pat)?;
        let (bound, mut next) = (self.block(), self.cur);
        let n = alts.len();
        for alt in alts {
            self.cur = next;
            self.or_choice.extend(alt);
            next = self.block();
            if n > 1 || else_branch.is_some() {
                self.test(pat, &v, next, init)?;
            }
            self.bind(pat, &v)?;
            self.end(Term::Goto(bound), next);
        }
        if let Some(e) = else_branch {
            // The temporaries of the initializer die before the `else` block.
            let top = self.scopes.len() - 1;
            self.emit_drops(top);
            let saved = std::mem::take(&mut self.scopes[top].drops);
            let never = self.temp(self.ty(e));
            self.temps(|s| s.into(&never, e))?;
            self.scopes[top].drops = saved;
        }
        self.end(Term::Unreachable, bound);
        self.schedule_bindings(pat, scope);
        Ok(())
    }
    /// Marks the temporaries extended until the end of the block by a `let`.
    fn extend(&mut self, e: ExprId, scope: usize) {
        let store = self.store;
        match &store[e] {
            Expr::Ref { expr, .. } => {
                self.extend_operand(*expr, scope);
                self.extend(*expr, scope);
            }
            Expr::Tuple { exprs } | Expr::Array(Array::ElementList { elements: exprs }) => {
                for x in exprs {
                    self.extend(*x, scope);
                }
            }
            Expr::RecordLit { fields, .. } => {
                for f in fields {
                    self.extend(f.expr, scope);
                }
            }
            Expr::Call { callee, args } if matches!(self.ty(*callee).kind(), TyKind::FnDef(d, _) if !matches!(d.0, CallableDefId::FunctionId(_))) => {
                for a in args {
                    self.extend(*a, scope);
                }
            }
            Expr::Cast { expr, .. } => self.extend(*expr, scope),
            Expr::Block { tail: Some(t), statements, .. } => {
                for s in statements {
                    if let Statement::Let { pat, .. } = s
                        && self.is_super(*pat)
                    {
                        self.supers.insert(*pat, scope);
                    }
                }
                self.extend(*t, scope);
                if matches!(store[*t], Expr::Ref { .. }) && self.since_2024(e) {
                    self.extended.insert(*t, scope);
                }
            }
            Expr::If { then_branch, else_branch, .. } => {
                self.extend(*then_branch, scope);
                if let Some(b) = else_branch {
                    self.extend(*b, scope);
                }
            }
            Expr::Match { arms, .. } => {
                for a in arms {
                    self.extend(a.expr, scope);
                }
            }
            _ => {}
        }
    }
    fn extend_operand(&mut self, e: ExprId, scope: usize) {
        self.extended.insert(e, scope);
        match &self.store[e] {
            Expr::Field { expr, .. } | Expr::UnaryOp { expr, op: UnaryOp::Deref } => self.extend_operand(*expr, scope),
            Expr::Index { base, .. } => self.extend_operand(*base, scope),
            _ => {}
        }
    }

    // ----- conditions -----
    fn has_let(&self, e: ExprId) -> bool {
        match &self.store[e] {
            Expr::Let { .. } => true,
            Expr::BinaryOp { op: Some(BinaryOp::LogicOp(LogicOp::And)), lhs, rhs } => {
                self.has_let(*lhs) || self.has_let(*rhs)
            }
            _ => false,
        }
    }
    /// Continues if `e` is true, otherwise leaves the scopes `depth..` towards `no`.
    fn cond(&mut self, e: ExprId, depth: usize, no: Block) -> Res<()> {
        let store = self.store;
        match &store[e] {
            Expr::BinaryOp { op: Some(BinaryOp::LogicOp(LogicOp::And)), lhs, rhs } => {
                self.cond(*lhs, depth, no)?;
                self.cond(*rhs, depth, no)
            }
            Expr::Let { pat, expr } => {
                let old = self.temp_scope;
                if self.since_2024(e) {
                    self.temp_scope = depth;
                }
                let v = self.place(*expr)?;
                self.temp_scope = old;
                let alts = self.alternatives(*pat)?;
                let bound = self.block();
                let n = alts.len();
                for (i, alt) in alts.into_iter().enumerate() {
                    self.or_choice.extend(alt);
                    let next = self.block();
                    self.test(*pat, &v, next, *expr)?;
                    self.bind(*pat, &v)?;
                    self.end(Term::Goto(bound), next);
                    if i + 1 == n {
                        self.exit(depth, no);
                    }
                }
                self.cur = bound;
                self.schedule_bindings(*pat, depth);
                Ok(())
            }
            _ => {
                let b = self.temp(self.bool_ty());
                self.temps(|s| s.into(&b, e))?;
                let (yes, fail) = (self.block(), self.block());
                self.end(Term::Switch { op: Operand::Copy(b.p), cases: vec![(0, fail)], other: yes }, fail);
                self.exit(depth, no);
                self.cur = yes;
                Ok(())
            }
        }
    }
    fn bool_cond(&mut self, d: &Place, e: ExprId) -> Res<()> {
        let (no, end) = (self.block(), self.block());
        let depth = self.push();
        self.cond(e, depth, no)?;
        self.set(d.clone(), Rvalue::Use(self.bits(1, self.bool_ty())));
        self.pop();
        self.end(Term::Goto(end), no);
        self.set(d.clone(), Rvalue::Use(self.bits(0, self.bool_ty())));
        self.end(Term::Goto(end), end);
        Ok(())
    }

    // ----- patterns -----
    fn simple_binding(&self, p: PatId) -> Option<BindingId> {
        match &self.store[p] {
            Pat::Bind { id, subpat: None }
                if matches!(self.infer.binding_mode(p), None | Some(BindingMode(ByRef::No, _)))
                    && self.infer.pat_adjustment(p).is_none_or(|a| a.is_empty()) =>
            {
                Some(*id)
            }
            _ => None,
        }
    }
    fn pat_bindings(&self, p: PatId, out: &mut Vec<(PatId, BindingId)>) {
        if let Pat::Bind { id, .. } = &self.store[p]
            && !out.iter().any(|x| x.1 == *id)
        {
            out.push((p, *id));
        }
        self.store[p].walk_child_pats(|c| self.pat_bindings(c, out));
    }
    fn bindings_of(&self, p: PatId) -> Vec<(PatId, BindingId)> {
        let mut v = vec![];
        self.pat_bindings(p, &mut v);
        v
    }
    fn binds_by_ref(&self, p: PatId) -> bool {
        self.bindings_of(p)
            .iter()
            .any(|(p, _)| matches!(self.infer.binding_mode(*p), Some(BindingMode(ByRef::Yes(_), _))))
    }
    fn schedule_bindings(&mut self, p: PatId, scope: usize) {
        for (_, b) in self.bindings_of(p) {
            let l = self.binding(b).p.local;
            self.schedule(l, scope);
        }
    }
    /// Possible choices for the `a | b` patterns that bind variables. The others are tested in place.
    fn alternatives(&self, p: PatId) -> Res<Vec<Vec<(PatId, PatId)>>> {
        let mut out = vec![vec![]];
        if let Pat::Or(alts) = &self.store[p] {
            if self.bindings_of(p).is_empty() {
                return Ok(out);
            }
            out = vec![];
            for a in alts {
                for mut c in self.alternatives(*a)? {
                    c.push((p, *a));
                    out.push(c);
                }
            }
            return Ok(out);
        }
        let mut kids = vec![];
        self.store[p].walk_child_pats(|c| kids.push(c));
        for k in kids {
            let ks = self.alternatives(k)?;
            out = out.iter().flat_map(|o| ks.iter().map(|k| o.iter().chain(k).copied().collect())).collect();
            if out.len() > 256 {
                bail!("too many or-patterns");
            }
        }
        Ok(out)
    }
    /// Matched place after the implicit dereferences of the pattern.
    fn pat_place(&self, p: PatId, v: &Pl<'db>) -> Res<Pl<'db>> {
        let mut v = v.clone();
        for a in self.infer.pat_adjustment(p).unwrap_or(&[]) {
            if a.kind != hir_ty::PatAdjust::BuiltinDeref {
                bail!("overloaded dereference in a pattern");
            }
            v = self.project(&v, Proj::Deref)?;
        }
        Ok(v)
    }
    /// Subpatterns and their places.
    fn sub_pats(&self, p: PatId, v: &Pl<'db>) -> Res<Vec<(PatId, Pl<'db>)>> {
        let db = self.cx.db;
        let tuple = |args: &[PatId], ellipsis: Option<u32>, n: usize| -> Vec<(PatId, u32)> {
            let k = ellipsis.map_or(args.len(), |x| x as usize);
            args.iter().enumerate().map(|(i, a)| (*a, if i < k { i } else { n - (args.len() - i) } as u32)).collect()
        };
        Ok(match &self.store[p] {
            Pat::Tuple { args, ellipsis } => {
                let TyKind::Tuple(ts) = v.ty.kind() else { bail!("tuple pattern on {:?}", v.ty) };
                tuple(args, *ellipsis, ts.len())
                    .into_iter()
                    .map(|(a, i)| Ok((a, self.project(v, Proj::Field(None, i))?)))
                    .collect::<Res<_>>()?
            }
            Pat::TupleStruct { args, ellipsis, .. } => {
                let Some(var) = self.infer.variant_resolution_for_pat(p) else { bail!("unresolved variant") };
                let vi = self.variant_index(var);
                tuple(args, *ellipsis, self.cx.field_count(var) as usize)
                    .into_iter()
                    .map(|(a, i)| Ok((a, self.project(v, Proj::Field(vi, i))?)))
                    .collect::<Res<_>>()?
            }
            Pat::Record { args, .. } => {
                let Some(var) = self.infer.variant_resolution_for_pat(p) else { bail!("unresolved variant") };
                let vi = self.variant_index(var);
                args.iter()
                    .map(|f| {
                        let Some(i) = var.fields(db).field(&f.name) else { bail!("unknown field") };
                        Ok((f.pat, self.project(v, Proj::Field(vi, u32::from(i.into_raw())))?))
                    })
                    .collect::<Res<_>>()?
            }
            Pat::Ref { pat, .. } if self.infer.is_skipped_ref_pat(p) => vec![(*pat, v.clone())],
            Pat::Ref { pat, .. } => vec![(*pat, self.project(v, Proj::Deref)?)],
            Pat::Bind { subpat: Some(s), .. } => vec![(*s, v.clone())],
            Pat::Slice { prefix, slice, suffix } => {
                let n = match v.ty.kind() {
                    TyKind::Array(_, n) => Some(self.cx.len(n)?),
                    _ => None,
                };
                let (a, b) = (prefix.len() as u64, suffix.len() as u64);
                let mut r = vec![];
                for (i, x) in prefix.iter().enumerate() {
                    r.push((*x, self.project(v, Proj::ConstIndex { offset: i as u64, from_end: false })?));
                }
                if let Some(s) = slice {
                    r.push((*s, self.project(v, Proj::Subslice { from: a, to: b })?));
                }
                for (i, x) in suffix.iter().enumerate() {
                    let back = b - i as u64;
                    let pr = match n {
                        Some(n) => Proj::ConstIndex { offset: n - back, from_end: false },
                        None => Proj::ConstIndex { offset: back, from_end: true },
                    };
                    r.push((*x, self.project(v, pr)?));
                }
                r
            }
            _ => vec![],
        })
    }
    fn check(&mut self, cond: Rvalue<'db>, no: Block) {
        let b = self.temp(self.bool_ty());
        self.set(b.p.clone(), cond);
        let yes = self.block();
        self.end(Term::Switch { op: Operand::Copy(b.p), cases: vec![(0, no)], other: yes }, yes);
    }
    fn test_eq(&mut self, v: &Pl<'db>, c: Operand<'db>, no: Block) -> Res<()> {
        let here = Operand::Copy(v.p.clone());
        match v.ty.kind() {
            _ if v.ty.is_scalar() => self.check(Rvalue::Bin(Bin::Eq, here, c), no),
            TyKind::Ref(_, t, _) if t.is_str() || matches!(t.kind(), TyKind::Slice(e) if e.is_u8()) => {
                self.check(Rvalue::BytesEq(here, c), no);
            }
            TyKind::Ref(_, t, _) if matches!(t.kind(), TyKind::Array(e, _) if e.is_u8()) => {
                self.check(Rvalue::BytesEq(here, c), no);
            }
            _ => {
                // Structured constant: `PartialEq::eq`.
                let Some(f) = self
                    .cx
                    .it()
                    .lang_items()
                    .PartialEq
                    .and_then(|t| t.trait_items(self.cx.db).method_by_name(&ty::name("eq")))
                else {
                    bail!("PartialEq not found")
                };
                let (k, a, b, r) = (
                    self.temp(v.ty),
                    self.temp(self.cx.mk_ref(v.ty)),
                    self.temp(self.cx.mk_ref(v.ty)),
                    self.temp(self.bool_ty()),
                );
                self.set(k.p.clone(), Rvalue::Use(c));
                self.set(a.p.clone(), Rvalue::Addr(v.p.clone()));
                self.set(b.p.clone(), Rvalue::Addr(k.p));
                self.call(
                    Callee::Fn(f, GenericArgs::new_from_slice(&[v.ty.into(), v.ty.into()])),
                    vec![Operand::Copy(a.p), Operand::Copy(b.p)],
                    &r,
                )?;
                self.check(Rvalue::Use(Operand::Copy(r.p)), no);
            }
        }
        Ok(())
    }
    fn pat_const(&mut self, e: ExprId, ty: Ty<'db>) -> Res<Operand<'db>> {
        match &self.store[e] {
            Expr::Literal(l) => self.literal(l, ty),
            Expr::UnaryOp { expr, op: UnaryOp::Neg } if let Expr::Literal(l) = &self.store[*expr] => {
                let t = self.temp(ty);
                let o = self.literal(l, ty)?;
                self.set(t.p.clone(), Rvalue::Un(Un::Neg, o));
                Ok(Operand::Copy(t.p))
            }
            _ => {
                let t = self.temp(ty);
                self.into_adj(&t, e, &[])?;
                Ok(Operand::Copy(t.p))
            }
        }
    }
    /// Checks that `v` matches the pattern, otherwise goes to `no`. Binds nothing. `from`: the expression that gives `v`,
    /// whose scope is where the names of the pattern are looked up.
    fn test(&mut self, p: PatId, v: &Pl<'db>, no: Block, from: ExprId) -> Res<()> {
        let store = self.store;
        let v = &self.pat_place(p, v)?;
        if let Some(var) = self.infer.variant_resolution_for_pat(p)
            && let VariantId::EnumVariantId(ev) = var
        {
            let n = ev.loc(self.cx.db).parent.enum_variants(self.cx.db).variants.len();
            if n > 1 {
                let t = self.temp(self.usize_ty());
                self.set(t.p.clone(), Rvalue::Variant(v.p.clone()));
                let yes = self.block();
                self.end(
                    Term::Switch {
                        op: Operand::Copy(t.p),
                        cases: vec![(ev.index(self.cx.db) as u128, yes)],
                        other: no,
                    },
                    yes,
                );
            }
        }
        match &store[p] {
            Pat::Or(alts) => {
                if let Some(a) = self.or_choice.get(&p).copied() {
                    return self.test(a, v, no, from);
                }
                let ok = self.block();
                for (i, a) in alts.iter().enumerate() {
                    let next = if i + 1 == alts.len() { no } else { self.block() };
                    self.test(*a, v, next, from)?;
                    self.end(Term::Goto(ok), next);
                }
                self.cur = ok;
            }
            Pat::Lit(e) => {
                let c = self.pat_const(*e, v.ty)?;
                self.test_eq(v, c, no)?;
            }
            Pat::Range { start, end, range_type } => {
                if let Some(s) = start {
                    let c = self.pat_const(*s, v.ty)?;
                    self.check(Rvalue::Bin(Bin::Ge, Operand::Copy(v.p.clone()), c), no);
                }
                if let Some(e) = end {
                    let c = self.pat_const(*e, v.ty)?;
                    self.check(
                        Rvalue::Bin(
                            if *range_type == RangeOp::Inclusive { Bin::Le } else { Bin::Lt },
                            Operand::Copy(v.p.clone()),
                            c,
                        ),
                        no,
                    );
                }
            }
            Pat::Path(path) if self.infer.variant_resolution_for_pat(p).is_none() => {
                let c = match self.infer.assoc_resolutions_for_pat(p) {
                    Some((CandidateId::ConstId(c), a)) => Const::Item(c, self.cx.norm(a)),
                    _ => match self.resolver_at(from).resolve_path_in_value_ns_fully(
                        self.cx.db,
                        path,
                        self.store.pat_path_hygiene(p),
                    ) {
                        Some(ValueNs::ConstId(c)) => Const::Item(c, GenericArgs::empty()),
                        Some(ValueNs::StructId(_)) => return Ok(()),
                        _ => bail!("pattern constant not found"),
                    },
                };
                self.test_eq(v, Operand::Const(c, v.ty), no)?;
            }
            Pat::Slice { prefix, slice, suffix } => {
                if let TyKind::Slice(_) = v.ty.kind() {
                    let n = self.temp(self.usize_ty());
                    self.set(n.p.clone(), Rvalue::Len(v.p.clone()));
                    let k = self.bits((prefix.len() + suffix.len()) as u128, self.usize_ty());
                    self.check(Rvalue::Bin(if slice.is_some() { Bin::Ge } else { Bin::Eq }, Operand::Copy(n.p), k), no);
                }
            }
            Pat::NotNull | Pat::Box { .. } | Pat::Deref { .. } => bail!("unsupported pattern"),
            _ => {}
        }
        for (s, sv) in self.sub_pats(p, v)? {
            self.test(s, &sv, no, from)?;
        }
        Ok(())
    }
    /// Binds the variables of the pattern, already checked.
    fn bind(&mut self, p: PatId, v: &Pl<'db>) -> Res<()> {
        let v = &self.pat_place(p, v)?;
        if let Some(a) = self.or_choice.get(&p).copied() {
            return self.bind(a, v);
        }
        if let Pat::Bind { id, .. } = &self.store[p] {
            let l = self.binding(*id);
            let rv = match self.infer.binding_mode(p) {
                Some(BindingMode(ByRef::Yes(_), _)) => Rvalue::Addr(v.p.clone()),
                _ => Rvalue::Use(self.take(v)),
            };
            self.set(l.p, rv);
        }
        if matches!(self.store[p], Pat::Or(_)) {
            return Ok(());
        }
        for (s, sv) in self.sub_pats(p, v)? {
            self.bind(s, &sv)?;
        }
        Ok(())
    }
    fn guard_aliases(&mut self, p: PatId, v: &Pl<'db>) -> Res<()> {
        let v = &self.pat_place(p, v)?;
        if let Some(a) = self.or_choice.get(&p).copied() {
            return self.guard_aliases(a, v);
        }
        if let Pat::Bind { id, .. } = &self.store[p] {
            match self.infer.binding_mode(p) {
                Some(BindingMode(ByRef::Yes(_), _)) => {
                    let l = self.binding(*id);
                    self.set(l.p, Rvalue::Addr(v.p.clone()));
                }
                _ => {
                    self.alias.insert(*id, v.clone());
                }
            }
        }
        for (s, sv) in self.sub_pats(p, v)? {
            self.guard_aliases(s, &sv)?;
        }
        Ok(())
    }

    // ----- assignment -----
    fn assignment(&mut self, target: PatId, value: ExprId) -> Res<()> {
        match &self.store[target] {
            Pat::Wild => {
                if self.is_place(value) {
                    self.place(value)?;
                } else {
                    self.to_temp(value, self.adj(value))?;
                }
                Ok(())
            }
            Pat::Expr(_) | Pat::Path(_) => {
                let v = self.to_temp(value, self.adj(value))?;
                self.assign_to(target, &v)
            }
            _ => {
                // Like `{ let (x, y) = value; a = x; b = y; }`: the rest of the value dies before.
                let scope = self.push();
                let parts = self.temps(|s| {
                    let v = s.place(value)?;
                    let mut parts = vec![];
                    s.assign_parts(target, &v, scope, &mut parts)?;
                    Ok(parts)
                })?;
                for (t, v) in parts {
                    self.assign_to(t, &v)?;
                }
                self.pop();
                Ok(())
            }
        }
    }
    fn assign_parts(&mut self, target: PatId, v: &Pl<'db>, scope: usize, out: &mut Vec<(PatId, Pl<'db>)>) -> Res<()> {
        let leaf = match &self.store[target] {
            Pat::Wild | Pat::Missing | Pat::Rest => return Ok(()),
            Pat::Expr(_) => true,
            Pat::Path(_) => self.infer.variant_resolution_for_pat(target).is_none(),
            _ => false,
        };
        if !leaf {
            for (s, sv) in self.sub_pats(target, v)? {
                self.assign_parts(s, &sv, scope, out)?;
            }
            return Ok(());
        }
        let t = self.temp(v.ty);
        let o = self.take(v);
        self.set(t.p.clone(), Rvalue::Use(o));
        self.schedule(t.p.local, scope);
        out.push((target, t));
        Ok(())
    }
    fn assign_to(&mut self, target: PatId, v: &Pl<'db>) -> Res<()> {
        let store = self.store;
        let dest = match &store[target] {
            Pat::Wild | Pat::Missing | Pat::Rest => return Ok(()),
            Pat::Expr(e) => self.place_adj(*e, &[])?,
            Pat::Path(path) if self.infer.variant_resolution_for_pat(target).is_none() => {
                let hygiene = self.store.pat_path_hygiene(target);
                // A local variable: looked up through the resolver, then by name.
                let found = match self.resolver.resolve_path_in_value_ns_fully(self.cx.db, path, hygiene) {
                    Some(ValueNs::LocalBinding(b)) => Some(b),
                    _ => None,
                };
                let Some(b) = found else { bail!("assignment target not found") };
                self.binding(b)
            }
            _ => {
                for (s, sv) in self.sub_pats(target, v)? {
                    self.assign_to(s, &sv)?;
                }
                return Ok(());
            }
        };
        let o = self.take(v);
        if self.cx.needs_drop(dest.ty) {
            // The old value is dropped; the new one is stored even if this drop panics.
            let on_unwind = match self.unwind() {
                Some(b) => b,
                None => self.resume_block(),
            };
            let pad = self.block();
            self.body.blocks[pad as usize] = Bb {
                stmts: vec![Stmt { dest: dest.p.clone(), rv: Rvalue::Use(o.clone()) }],
                term: Term::Goto(on_unwind),
            };
            let next = self.block();
            self.end(Term::Drop { place: dest.p.clone(), target: next, unwind: Some(pad) }, next);
        }
        self.set(dest.p, Rvalue::Use(o));
        Ok(())
    }
}

fn float_bits(s: &str, ty: Ty<'_>) -> Res<u128> {
    let s = s.replace('_', "");
    Ok(if matches!(ty.kind(), TyKind::Float(rustc_type_ir::FloatTy::F32)) {
        s.parse::<f32>().map_err(|e| e.to_string())?.to_bits() as u128
    } else {
        s.parse::<f64>().map_err(|e| e.to_string())?.to_bits() as u128
    })
}
