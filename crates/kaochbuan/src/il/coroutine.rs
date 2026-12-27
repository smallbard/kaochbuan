//! `async` bodies: the IL of a body that contains `yield`s becomes two ordinary functions, `poll` and the
//! drop of the future (ADR 0003).
//!
//! A future contains its state, its captures, and the registers that survive a suspension. Accesses to these
//! registers target the future directly, never a copy: their address is stable once the future is pinned.
use hir_def::{VariantId, expr_store::ExpressionStore};
use hir_ty::{
    InferenceResult,
    db::InternedCoroutineId,
    next_solver::{GenericArgs, Region, Ty, TyKind},
};
use rustc_type_ir::{
    ClosureKind, Interner,
    inherent::{GenericArgs as _, IntoKind, Ty as _},
};

use crate::{
    Res, bail,
    il::{ty::Cx, *},
};

/// States: never started, finished, interrupted by a panic, then one per suspension.
const DONE: u128 = 1;
const BROKEN: u128 = 2;
const FIRST: u128 = 3;
/// Fixed fields of a future: its state and its captures.
pub const STATE: u32 = 0;
pub const UPVARS: u32 = 1;
/// Parameters of the body: the captures, then the `Context` given at each resumption.
const THIS: Local = 1;
const CONTEXT: Local = 2;

/// A translated `async` body. The future is known there only by its fields: `(*_1).n`.
#[derive(PartialEq)]
pub struct Coroutine<'db> {
    pub poll: Body<'db>,
    pub drop: Body<'db>,
    /// Types of the fields, in the parameters of the body.
    pub fields: Vec<Ty<'db>>,
    /// Fields that can be useful at the same time: they are not allowed to share their place.
    clash: Vec<Bits>,
}
impl Coroutine<'_> {
    pub fn clash(&self, a: usize, b: usize) -> bool {
        self.clash[a].has(b)
    }
}

#[derive(Clone, PartialEq, Default)]
struct Bits(Vec<u64>);
impl Bits {
    fn new(n: usize) -> Bits {
        Bits(vec![0; n.div_ceil(64)])
    }
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 != 0
    }
    fn add(&mut self, i: Local) {
        self.0[i as usize / 64] |= 1 << (i % 64);
    }
    fn cut(&mut self, i: Local) {
        self.0[i as usize / 64] &= !(1 << (i % 64));
    }
    /// True if something was added.
    fn join(&mut self, o: &Bits) -> bool {
        let mut c = false;
        for (a, b) in self.0.iter_mut().zip(&o.0) {
            c |= *b & !*a != 0;
            *a |= b;
        }
        c
    }
    fn iter(&self) -> impl Iterator<Item = usize> {
        self.0.iter().enumerate().flat_map(|(w, b)| (0..64).filter(move |i| b >> i & 1 != 0).map(move |i| w * 64 + i))
    }
}

/// What an instruction reads, and the register it replaces entirely.
#[derive(Default)]
struct Effect {
    uses: Vec<Local>,
    def: Option<Local>,
    dest: Option<Local>,
    borrow: Option<Local>,
}
impl Effect {
    fn read(&mut self, p: &Place) {
        self.uses.push(p.local);
        self.index(p);
    }
    fn index(&mut self, p: &Place) {
        for x in &p.proj {
            if let Proj::Index(l) = x {
                self.uses.push(*l);
            }
        }
    }
    fn write(&mut self, p: &Place) {
        self.index(p);
        if p.proj.is_empty() {
            self.def = Some(p.local);
        }
        // Writing through a pointer reads it; writing a part of the register reads nothing of it.
        if p.proj.contains(&Proj::Deref) {
            self.uses.push(p.local);
        } else {
            self.dest = Some(p.local);
        }
    }
    fn part(&mut self, p: Part<'_, '_>) {
        match p {
            Part::Operand(Operand::Copy(p) | Operand::Move(p)) | Part::Place(Access::Look | Access::Drop, p) => {
                self.read(p);
            }
            Part::Operand(Operand::Const(..)) => {}
            Part::Place(Access::Borrow, p) => {
                self.read(p);
                if !p.proj.contains(&Proj::Deref) {
                    self.borrow = Some(p.local);
                }
            }
            Part::Place(Access::Write, p) => self.write(p),
            Part::Local(l) => self.uses.push(*l),
        }
    }
    fn stmt(s: &Stmt<'_>) -> Effect {
        let mut e = Effect::default();
        s.parts(&mut |p| e.part(p));
        e
    }
    fn term(t: &Term<'_>) -> Effect {
        let mut e = Effect::default();
        t.parts(&mut |p| e.part(p));
        if let Term::Return = t {
            e.uses.push(RET);
        }
        e
    }
    /// Registers alive before the instruction, from those alive after it.
    fn before(&self, live: &mut Bits) {
        if let Some(d) = self.def {
            live.cut(d);
        }
        for u in &self.uses {
            live.add(*u);
        }
    }
}

fn reach(b: &Body<'_>, from: Vec<Block>, stop: bool) -> Vec<bool> {
    let (mut seen, mut todo) = (vec![false; b.blocks.len()], from);
    while let Some(x) = todo.pop() {
        if std::mem::replace(&mut seen[x as usize], true) {
            continue;
        }
        let t = &b.blocks[x as usize].term;
        if !(stop && matches!(t, Term::Yield { .. })) {
            todo.extend(t.succ());
        }
    }
    seen
}

/// What an `async` body keeps from one instruction to the next.
struct Flow<'a, 'db> {
    body: &'a Body<'db>,
    /// Registers whose scope ends at the entry of each block.
    ends: Vec<Vec<Local>>,
    /// Blocks that `poll` can reach: the others are only used by the drop.
    run: Vec<bool>,
    /// Registers read later, at the entry of each block.
    live: Vec<Bits>,
    /// Registers whose address may have been taken and whose scope has not ended, at the entry of each block reached.
    lent: Vec<Option<Bits>>,
}
impl<'a, 'db> Flow<'a, 'db> {
    fn of(body: &'a Body<'db>, dead: &[(Block, Local)]) -> Flow<'a, 'db> {
        let mut ends: Vec<Vec<Local>> = vec![vec![]; body.blocks.len()];
        for (b, l) in dead {
            ends[*b as usize].push(*l);
        }
        let resumed = body.blocks.iter().filter_map(|b| match b.term {
            Term::Yield { target, .. } => Some(target),
            _ => None,
        });
        let run = reach(body, std::iter::once(0).chain(resumed).collect(), true);
        let mut f = Flow { body, ends, run, live: vec![], lent: vec![] };
        f.live = f.read_later();
        f.lent = f.borrowed();
        f
    }
    fn none(&self) -> Bits {
        Bits::new(self.body.locals.len())
    }
    /// The return of a drop returns nothing: only that of `poll` reads `_0`.
    fn last(&self, b: usize) -> Effect {
        match &self.body.blocks[b].term {
            Term::Return if !self.run[b] => Effect::default(),
            t => Effect::term(t),
        }
    }
    fn after(&self, live: &[Bits], b: usize) -> Bits {
        let mut l = self.none();
        for s in self.body.blocks[b].term.succ() {
            l.join(&live[s as usize]);
        }
        l
    }
    /// Backwards.
    fn read_later(&self) -> Vec<Bits> {
        let n = self.body.blocks.len();
        let seen = reach(self.body, vec![0], false);
        let mut live = vec![self.none(); n];
        let mut before: Vec<Vec<Block>> = vec![vec![]; n];
        for b in 0..n {
            for s in self.body.blocks[b].term.succ() {
                before[s as usize].push(b as Block);
            }
        }
        let mut todo: Vec<Block> = (0..n as Block).filter(|b| seen[*b as usize]).collect();
        while let Some(b) = todo.pop() {
            let b = b as usize;
            let mut l = self.after(&live, b);
            self.last(b).before(&mut l);
            for s in self.body.blocks[b].stmts.iter().rev() {
                Effect::stmt(s).before(&mut l);
            }
            if live[b].join(&l) {
                todo.extend(&before[b]);
            }
        }
        live
    }
    /// Forwards.
    fn borrowed(&self) -> Vec<Option<Bits>> {
        let mut lent: Vec<Option<Bits>> = vec![None; self.body.blocks.len()];
        lent[0] = Some(self.none());
        let mut todo = vec![0 as Block];
        while let Some(b) = todo.pop() {
            let l = self.borrows(b as usize, lent[b as usize].as_ref().unwrap()).pop().unwrap();
            for s in self.body.blocks[b as usize].term.succ() {
                let new = match &mut lent[s as usize] {
                    Some(o) => o.join(&l),
                    e => {
                        *e = Some(l.clone());
                        true
                    }
                };
                if new {
                    todo.push(s);
                }
            }
        }
        lent
    }
    /// Borrows at the start of a block, then after each of its instructions.
    fn borrows(&self, b: usize, start: &Bits) -> Vec<Bits> {
        let mut l = start.clone();
        for e in &self.ends[b] {
            l.cut(*e);
        }
        let mut all = vec![l];
        for s in &self.body.blocks[b].stmts {
            let mut l = all.last().unwrap().clone();
            if let Some(x) = Effect::stmt(s).borrow {
                l.add(x);
            }
            all.push(l);
        }
        all
    }
    /// Registers that must survive a suspension.
    fn kept(&self) -> Bits {
        let mut kept = self.none();
        kept.add(THIS);
        for (b, bb) in self.body.blocks.iter().enumerate() {
            if !matches!(bb.term, Term::Yield { .. }) {
                continue;
            }
            kept.join(&self.after(&self.live, b));
            kept.join(self.borrows(b, self.lent[b].as_ref().unwrap()).last().unwrap());
        }
        // Returned by each resumption, and never borrowed.
        kept.cut(CONTEXT);
        kept
    }
    /// Among `n` fields, those that are useful at the same time. `field`: that of each register.
    fn clash(&self, field: &[Option<u32>], n: usize) -> Vec<Bits> {
        let mut clash = vec![Bits::new(n); n];
        let mut together = |live: &Bits, lent: &Bits, e: &Effect| {
            let mut l = live.clone();
            l.join(lent);
            for u in e.uses.iter().chain(&e.dest).chain(&e.borrow) {
                l.add(*u);
            }
            let f: Vec<u32> = l.iter().filter_map(|l| field[l]).collect();
            let mut all = Bits::new(n);
            for x in &f {
                all.add(*x);
            }
            for x in &f {
                clash[*x as usize].join(&all);
            }
        };
        for (b, bb) in self.body.blocks.iter().enumerate() {
            let Some(start) = &self.lent[b] else { continue };
            let at = self.borrows(b, start);
            let mut l = self.after(&self.live, b);
            let e = self.last(b);
            together(&l, &at[bb.stmts.len()], &e);
            e.before(&mut l);
            for (i, s) in bb.stmts.iter().enumerate().rev() {
                let e = Effect::stmt(s);
                together(&l, &at[i + 1], &e);
                e.before(&mut l);
            }
            together(&l, &at[0], &Effect::default());
        }
        clash
    }
}

/// Suspension: its block, then where to resume and where to drop.
type Suspension = (Block, Block, Block);
/// Place of a field of the future.
fn at(f: u32) -> Place {
    Place::from(THIS).then(Proj::Deref).then(Proj::Field(None, f))
}
fn push<'db>(b: &mut Body<'db>, stmts: Vec<Stmt<'db>>, term: Term<'db>) -> Block {
    b.blocks.push(Bb { stmts, term });
    b.blocks.len() as Block - 1
}
fn state<'db>(s: u128, u32t: Ty<'db>) -> Stmt<'db> {
    Stmt { dest: at(STATE), rv: Rvalue::Use(Operand::Const(Const::Bits(s), u32t)) }
}
/// Erases the blocks not reached.
fn clear(b: &mut Body<'_>, seen: &[bool]) {
    for (b, s) in b.blocks.iter_mut().zip(seen) {
        if !s {
            *b = Bb { stmts: vec![], term: Term::Unreachable };
        }
    }
}
/// Frees block 0, which will choose what follows; the old one gets another number, and so do the suspensions.
fn free_entry(b: &mut Body<'_>, yields: &[Suspension]) -> (Block, Vec<Suspension>) {
    let first = std::mem::replace(&mut b.blocks[0], Bb { stmts: vec![], term: Term::Unreachable });
    let to = push(b, first.stmts, first.term);
    let moved = |b: Block| if b == 0 { to } else { b };
    for b in &mut b.blocks {
        b.term.targets_mut(&mut |x| *x = moved(*x));
    }
    (to, yields.iter().map(|y| (moved(y.0), moved(y.1), moved(y.2))).collect())
}
/// State of each suspension, and the block chosen by `f`.
fn resumptions(yields: &[Suspension], f: fn(&Suspension) -> Block) -> impl Iterator<Item = (u128, Block)> {
    yields.iter().enumerate().map(move |(i, y)| (FIRST + i as u128, f(y)))
}

/// `dead`: registers whose scope ended before the entry of a block.
pub fn split<'db>(
    cx: &Cx<'db>,
    id: InternedCoroutineId<'db>,
    me: Ty<'db>,
    mut body: Body<'db>,
    dead: &[(Block, Local)],
) -> Res<Coroutine<'db>> {
    let it = cx.it();
    let seen = reach(&body, vec![0], false);
    clear(&mut body, &seen);
    let yields: Vec<Suspension> = body
        .blocks
        .iter()
        .enumerate()
        .filter_map(
            |(b, bb)| if let Term::Yield { target, drop } = bb.term { Some((b as Block, target, drop)) } else { None },
        )
        .collect();

    // The future starts with its state and its captures.
    let flow = Flow::of(&body, dead);
    let mut field = vec![None; body.locals.len()];
    let mut fields = vec![Ty::new_uint(it, rustc_type_ir::UintTy::U32), body.locals[THIS as usize]];
    field[THIS as usize] = Some(UPVARS);
    for l in flow.kept().iter().filter(|l| *l != THIS as usize) {
        field[l] = Some(fields.len() as u32);
        fields.push(body.locals[l]);
    }
    let clash = flow.clash(&field, fields.len());

    let value = into_fields(cx, &mut body, &mut field);
    let drop = drop_of(cx, body.clone(), &yields, me);
    let result = match field[RET as usize] {
        Some(f) => (Operand::Move(at(f)), fields[f as usize]),
        None => (Operand::Move(value.into()), body.locals[value as usize]),
    };
    let poll = poll_of(cx, id, body, &yields, me, fields[STATE as usize], result)?;
    poll.verify("split", true);
    drop.verify("split", true);
    Ok(Coroutine { poll, drop, fields, clash })
}

/// Replaces the saved registers by their field. Returns the register of the result: `_0` will be that of `poll`.
fn into_fields<'db>(cx: &Cx<'db>, body: &mut Body<'db>, field: &mut Vec<Option<u32>>) -> Local {
    let value = body.locals.len() as Local;
    body.locals.push(body.locals[RET as usize]);
    field.push(field[RET as usize]);
    indices(body, field, Ty::new_usize(cx.it()));
    body.places_mut(&mut |p| match field.get(p.local as usize).copied().flatten() {
        Some(f) => {
            p.local = THIS;
            p.proj.splice(0..0, [Proj::Deref, Proj::Field(None, f)]);
        }
        None => {
            if p.local == RET {
                p.local = value;
            }
        }
    });
    // A saved register no longer has a place in the frame.
    for (l, f) in field.iter().enumerate() {
        if f.is_some() {
            body.locals[l] = cx.unit();
        }
    }
    value
}

/// Drop of a future: what its suspension keeps alive.
fn drop_of<'db>(cx: &Cx<'db>, mut b: Body<'db>, yields: &[Suspension], me: Ty<'db>) -> Body<'db> {
    let (_, yields) = free_entry(&mut b, yields);
    let seen = reach(&b, yields.iter().map(|y| y.2).collect(), false);
    clear(&mut b, &seen);
    (b.args, b.locals[RET as usize], b.locals[THIS as usize]) = (1, cx.unit(), cx.mk_ptr(me));
    let (done, resume) = (push(&mut b, vec![], Term::Return), push(&mut b, vec![], Term::Resume));
    let fresh = push(&mut b, vec![], Term::Drop { place: at(UPVARS), target: done, unwind: Some(resume) });
    let cases = std::iter::once((0, fresh)).chain(resumptions(&yields, |y| y.2)).collect();
    b.blocks[0].term = Term::Switch { op: Operand::Copy(at(STATE)), cases, other: done };
    b
}

/// `Future::poll`. `result`: the value of the body, and its type.
fn poll_of<'db>(
    cx: &Cx<'db>,
    id: InternedCoroutineId<'db>,
    mut b: Body<'db>,
    yields: &[Suspension],
    me: Ty<'db>,
    u32t: Ty<'db>,
    (result, result_ty): (Operand<'db>, Ty<'db>),
) -> Res<Body<'db>> {
    let it = cx.it();
    let li = it.lang_items();
    let (Some(ready), Some(pending), Some(out)) = (li.PollReady, li.PollPending, li.Poll) else {
        bail!("Poll not found")
    };
    let (first, yields) = free_entry(&mut b, yields);
    let seen = reach(&b, std::iter::once(first).chain(yields.iter().map(|y| y.1)).collect(), true);
    clear(&mut b, &seen);
    b.locals[RET as usize] = Ty::new_adt(it, out.into(), GenericArgs::new_from_slice(&[result_ty.into()]));
    b.locals[THIS as usize] = cx.mk_ref(me);
    let give = |v, values| Stmt { dest: RET.into(), rv: Rvalue::Aggregate(Some(VariantId::EnumVariantId(v)), values) };
    for (i, bb) in b.blocks.iter_mut().enumerate() {
        match bb.term {
            Term::Return => bb.stmts.extend([give(ready, vec![result.clone()]), state(DONE, u32t)]),
            Term::Yield { .. } => {
                let Some(n) = yields.iter().position(|y| y.0 as usize == i) else { bail!("unknown suspension") };
                bb.stmts.extend([give(pending, vec![]), state(FIRST + n as u128, u32t)]);
                bb.term = Term::Return;
            }
            _ => {}
        }
    }
    let bt = Ty::new_bool(it);
    let (was, refused) = (b.locals.len() as Local, b.locals.len() as Local + 1);
    b.locals.extend([u32t, bt]);
    let dead = push(&mut b, vec![], Term::Unreachable);
    let mut refuse = |s: u128, check| {
        let no = Stmt { dest: refused.into(), rv: Rvalue::Use(Operand::Const(Const::Bits(0), bt)) };
        push(
            &mut b,
            vec![state(s, u32t), no],
            Term::Assert {
                cond: Operand::Copy(refused.into()),
                expected: true,
                check,
                target: dead,
                unwind: None,
                at: Some(id.loc(cx.db).expr),
            },
        )
    };
    let (again, broken) = (refuse(DONE, Check::Resumed), refuse(BROKEN, Check::ResumedPanic));
    let cases =
        [(0, first), (DONE, again), (BROKEN, broken)].into_iter().chain(resumptions(&yields, |y| y.1)).collect();
    b.blocks[0] = Bb {
        // True until proven otherwise: a panic has nothing else to note.
        stmts: vec![Stmt { dest: was.into(), rv: Rvalue::Use(Operand::Copy(at(STATE))) }, state(BROKEN, u32t)],
        term: Term::Switch { op: Operand::Copy(was.into()), cases, other: dead },
    };
    Ok(b)
}

/// Type of the future, in the parameters of its body. `by_move`: the one given by a consumed `async` closure.
pub fn type_of<'db>(cx: &Cx<'db>, id: InternedCoroutineId<'db>, by_move: bool) -> Res<Ty<'db>> {
    let l = id.loc(cx.db);
    let infer = InferenceResult::of(cx.db, l.owner);
    if !by_move {
        return Ok(cx.norm(infer.expr_ty(l.expr)));
    }
    called(cx, infer.expr_ty(ExpressionStore::closure_for_coroutine(l.expr)), ClosureKind::FnOnce)
}
/// Future returned by an `async` closure called this way.
pub fn called<'db>(cx: &Cx<'db>, closure: Ty<'db>, kind: ClosureKind) -> Res<Ty<'db>> {
    let TyKind::CoroutineClosure(id, a) = closure.kind() else { bail!("async closure expected") };
    let a = a.as_coroutine_closure();
    let sig = cx.open(a.coroutine_closure_sig().map_bound(|s| {
        s.to_coroutine_given_kind_and_upvars(
            cx.it(),
            a.parent_args(),
            cx.it().coroutine_for_closure(id),
            kind,
            Region::new_erased(cx.it()),
            a.tupled_upvars_ty(),
            a.coroutine_captures_by_ref_ty(),
        )
    }));
    Ok(sig)
}

/// An index must be a register of the frame: those saved in the future are copied before use.
fn indices<'db>(body: &mut Body<'db>, field: &[Option<u32>], usize_ty: Ty<'db>) {
    let Body { locals, blocks, .. } = body;
    for b in blocks {
        let mut out = vec![];
        let mut copy = |l: &mut Local, out: &mut Vec<Stmt<'db>>| {
            if field.get(*l as usize).copied().flatten().is_some() {
                locals.push(usize_ty);
                let t = locals.len() as Local - 1;
                out.push(Stmt { dest: t.into(), rv: Rvalue::Use(Operand::Copy((*l).into())) });
                *l = t;
            }
        };
        let mut part = |p: PartMut<'_, 'db>, out: &mut Vec<_>| match p {
            PartMut::Operand(Operand::Copy(p) | Operand::Move(p)) | PartMut::Place(_, p) => {
                for x in &mut p.proj {
                    if let Proj::Index(l) = x {
                        copy(l, out);
                    }
                }
            }
            PartMut::Operand(Operand::Const(..)) => {}
            PartMut::Local(l) => copy(l, out),
        };
        for mut s in std::mem::take(&mut b.stmts) {
            s.parts_mut(&mut |p| part(p, &mut out));
            out.push(s);
        }
        b.term.parts_mut(&mut |p| part(p, &mut out));
        b.stmts = out;
    }
}

/// The future of a type, if it is one, and the parameters of its body.
pub fn of<'db>(t: Ty<'db>) -> Option<(InternedCoroutineId<'db>, bool, GenericArgs<'db>)> {
    let TyKind::Coroutine(id, a) = t.kind() else { return None };
    let c = a.as_coroutine();
    // `()`: the body does not come from a closure.
    Some((
        id.0,
        matches!(c.kind_ty().kind(), TyKind::Int(_)) && c.kind_ty().to_opt_closure_kind() == Some(ClosureKind::FnOnce),
        GenericArgs::new_from_slice(c.parent_args()),
    ))
}
