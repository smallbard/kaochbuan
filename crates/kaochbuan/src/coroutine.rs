//! Corps `async` : l'IL d'un corps qui contient des `yield` devient deux fonctions ordinaires, `poll` et la
//! destruction du futur (ADR 0002).
//!
//! Un futur contient son état, ses captures, et les registres qui survivent à une suspension. Les accès à ces
//! registres visent directement le futur, jamais une copie : leur adresse est stable une fois le futur épinglé.
use hir_def::{VariantId, expr_store::ExpressionStore};
use hir_ty::{InferenceResult, db::InternedCoroutineId, next_solver::{GenericArgs, Region, Ty, TyKind}};
use rustc_type_ir::{ClosureKind, Interner, inherent::{GenericArgs as _, IntoKind, Ty as _}};

use crate::{Res, bail, il::*, lower::for_places, ty::Cx};

/// États : jamais lancé, terminé, interrompu par un panic, puis un par suspension.
const DONE: u128 = 1;
const BROKEN: u128 = 2;
const FIRST: u128 = 3;
/// Champs fixes d'un futur : son état et ses captures.
pub const STATE: u32 = 0;
pub const UPVARS: u32 = 1;
/// Paramètres du corps : les captures, puis le `Context` donné à chaque reprise.
const THIS: Local = 1;
const CONTEXT: Local = 2;

/// Un corps `async` traduit. Le futur n'y est connu que par ses champs : `(*_1).n`.
#[derive(PartialEq)]
pub struct Coroutine<'db> {
    pub poll: Body<'db>,
    pub drop: Body<'db>,
    /// Types des champs, dans les paramètres du corps.
    pub fields: Vec<Ty<'db>>,
    /// Champs qui peuvent être utiles en même temps : ils n'ont pas le droit de partager leur place.
    clash: Vec<Bits>,
}
impl Coroutine<'_> { pub fn clash(&self, a: usize, b: usize) -> bool { self.clash[a].has(b) } }

#[derive(Clone, PartialEq, Default)]
struct Bits(Vec<u64>);
impl Bits {
    fn new(n: usize) -> Bits { Bits(vec![0; n.div_ceil(64)]) }
    fn has(&self, i: usize) -> bool { self.0[i / 64] >> (i % 64) & 1 != 0 }
    fn add(&mut self, i: Local) { self.0[i as usize / 64] |= 1 << (i % 64); }
    fn cut(&mut self, i: Local) { self.0[i as usize / 64] &= !(1 << (i % 64)); }
    /// Vrai si quelque chose a été ajouté.
    fn join(&mut self, o: &Bits) -> bool { let mut c = false; for (a, b) in self.0.iter_mut().zip(&o.0) { c |= *b & !*a != 0; *a |= b; } c }
    fn iter(&self) -> impl Iterator<Item = usize> { self.0.iter().enumerate().flat_map(|(w, b)| (0..64).filter(move |i| b >> i & 1 != 0).map(move |i| w * 64 + i)) }
}

/// Ce qu'une instruction lit, et le registre qu'elle remplace entièrement.
#[derive(Default)]
struct Effect { uses: Vec<Local>, def: Option<Local>, dest: Option<Local>, borrow: Option<Local> }
impl Effect {
    fn read(&mut self, p: &Place) { self.uses.push(p.local); self.index(p); }
    fn index(&mut self, p: &Place) { for x in &p.proj { if let Proj::Index(l) = x { self.uses.push(*l); } } }
    fn write(&mut self, p: &Place) {
        self.index(p);
        if p.proj.is_empty() { self.def = Some(p.local); }
        // Écrire à travers un pointeur le lit ; écrire une partie du registre n'en lit rien.
        if p.proj.contains(&Proj::Deref) { self.uses.push(p.local); } else { self.dest = Some(p.local); }
    }
    fn op(&mut self, o: &Operand<'_>) { if let Operand::Copy(p) | Operand::Move(p) = o { self.read(p); } }
    fn stmt(s: &Stmt<'_>) -> Effect {
        let mut e = Effect::default();
        match &s.rv {
            Rvalue::Use(o) | Rvalue::Un(_, o) | Rvalue::Cast(_, o) | Rvalue::Union(_, o) | Rvalue::Repeat(o) => e.op(o),
            Rvalue::Bin(_, a, b) | Rvalue::Checked(_, a, b) | Rvalue::BytesEq(a, b) => { e.op(a); e.op(b); }
            Rvalue::Aggregate(_, os) => os.iter().for_each(|o| e.op(o)),
            Rvalue::Variant(p) | Rvalue::Discr(p) | Rvalue::Len(p) => e.read(p),
            Rvalue::Addr(p) => { e.read(p); if !p.proj.contains(&Proj::Deref) { e.borrow = Some(p.local); } }
        }
        e.write(&s.dest);
        e
    }
    fn term(t: &Term<'_>) -> Effect {
        let mut e = Effect::default();
        match t {
            Term::Switch { op, .. } | Term::Raise(op) => e.op(op),
            Term::Assert { cond, check, .. } => { e.op(cond); if let Check::Bounds(i, n) = check { e.uses.extend([*i, *n]); } }
            Term::Drop { place, .. } => e.read(place),
            Term::Call { func, args, dest, .. } => { if let Callee::Ptr(o) = func { e.op(o); } args.iter().for_each(|o| e.op(o)); e.write(dest); }
            Term::Return => e.uses.push(RET),
            Term::Goto(_) | Term::Yield { .. } | Term::Resume | Term::Unreachable => {}
        }
        e
    }
    /// Registres vivants avant l'instruction, d'après ceux qui le sont après.
    fn before(&self, live: &mut Bits) { if let Some(d) = self.def { live.cut(d); } for u in &self.uses { live.add(*u); } }
}

fn succ(t: &Term<'_>) -> Vec<Block> { let mut v = vec![]; crate::elaborate::succ(t, |b| v.push(b)); v }
fn reach(b: &Body<'_>, from: Vec<Block>, stop: bool) -> Vec<bool> {
    let (mut seen, mut todo) = (vec![false; b.blocks.len()], from);
    while let Some(x) = todo.pop() {
        if std::mem::replace(&mut seen[x as usize], true) { continue; }
        let t = &b.blocks[x as usize].term;
        if !(stop && matches!(t, Term::Yield { .. })) { todo.extend(succ(t)); }
    }
    seen
}

/// `dead` : registres dont la portée s'est terminée avant l'entrée d'un bloc.
pub fn split<'db>(cx: &Cx<'db>, id: InternedCoroutineId<'db>, me: Ty<'db>, mut body: Body<'db>, dead: &[(Block, Local)]) -> Res<Coroutine<'db>> {
    let it = cx.it();
    let (n, nl) = (body.blocks.len(), body.locals.len());
    let li = it.lang_items();
    let (Some(ready), Some(pending)) = (li.PollReady, li.PollPending) else { bail!("Poll introuvable") };
    let seen = reach(&body, vec![0], false);
    for (b, s) in body.blocks.iter_mut().zip(&seen) { if !s { *b = Bb { stmts: vec![], term: Term::Unreachable }; } }
    let mut ends: Vec<Vec<Local>> = vec![vec![]; n];
    for (b, l) in dead { ends[*b as usize].push(*l); }

    // Le retour d'un abandon ne rend rien : seul celui de `poll` lit `_0`.
    let run = { let mut t = vec![0]; t.extend(body.blocks.iter().filter_map(|b| match b.term { Term::Yield { target, .. } => Some(target), _ => None })); reach(&body, t, true) };
    let last = |b: usize| match &body.blocks[b].term { Term::Return if !run[b] => Effect::default(), t => Effect::term(t) };

    // Registres lus plus tard : d'arrière en avant.
    let mut live = vec![Bits::new(nl); n];
    let mut before: Vec<Vec<Block>> = vec![vec![]; n];
    for b in 0..n { for s in succ(&body.blocks[b].term) { before[s as usize].push(b as Block); } }
    let out = |live: &[Bits], b: usize| { let mut l = Bits::new(nl); for s in succ(&body.blocks[b].term) { l.join(&live[s as usize]); } l };
    let mut todo: Vec<Block> = (0..n as Block).filter(|b| seen[*b as usize]).collect();
    while let Some(b) = todo.pop() {
        let b = b as usize;
        let mut l = out(&live, b);
        last(b).before(&mut l);
        for s in body.blocks[b].stmts.iter().rev() { Effect::stmt(s).before(&mut l); }
        if live[b].join(&l) { todo.extend(&before[b]); }
    }
    // Registres dont l'adresse a pu être prise, et dont la portée n'est pas terminée : d'avant en arrière.
    let mut lent: Vec<Option<Bits>> = vec![None; n];
    let ended = |b: usize, l: &mut Bits| for e in &ends[b] { l.cut(*e); };
    lent[0] = Some(Bits::new(nl));
    let mut todo = vec![0 as Block];
    while let Some(b) = todo.pop() {
        let b = b as usize;
        let mut l = lent[b].clone().unwrap();
        ended(b, &mut l);
        for s in &body.blocks[b].stmts { if let Some(x) = Effect::stmt(s).borrow { l.add(x); } }
        for s in succ(&body.blocks[b].term) {
            let new = match &mut lent[s as usize] { Some(o) => o.join(&l), e => { *e = Some(l.clone()); true } };
            if new { todo.push(s); }
        }
    }
    let mut kept = Bits::new(nl);
    kept.add(THIS);
    let mut yields = vec![];
    for b in 0..n {
        let Term::Yield { target, drop } = body.blocks[b].term else { continue };
        yields.push((b, target, drop));
        kept.join(&out(&live, b));
        let mut l = lent[b].clone().unwrap();
        ended(b, &mut l);
        for s in &body.blocks[b].stmts { if let Some(x) = Effect::stmt(s).borrow { l.add(x); } }
        kept.join(&l);
    }
    // Rendu par chaque reprise, et jamais emprunté.
    kept.cut(CONTEXT);

    let this = body.locals[THIS as usize];
    // Le futur commence par son état et ses captures.
    let mut field = vec![None; nl];
    let mut fields = vec![Ty::new_uint(it, rustc_type_ir::UintTy::U32), this];
    field[THIS as usize] = Some(UPVARS);
    for l in kept.iter().filter(|l| *l != THIS as usize) { field[l] = Some(fields.len() as u32); fields.push(body.locals[l]); }
    let mut clash = vec![Bits::new(fields.len()); fields.len()];
    let mut together = |live: &Bits, lent: &Bits, e: &Effect| {
        let mut l = live.clone();
        l.join(lent);
        for u in e.uses.iter().chain(&e.dest).chain(&e.borrow) { l.add(*u); }
        let f: Vec<u32> = l.iter().filter_map(|l| field[l]).collect();
        let mut all = Bits::new(clash.len());
        for x in &f { all.add(*x); }
        for x in &f { clash[*x as usize].join(&all); }
    };
    for b in 0..n {
        let Some(start) = &lent[b] else { continue };
        // Emprunts après chaque instruction.
        let mut at = vec![start.clone()];
        ended(b, &mut at[0]);
        let bb = &body.blocks[b];
        for s in &bb.stmts { let mut l = at.last().unwrap().clone(); if let Some(x) = Effect::stmt(s).borrow { l.add(x); } at.push(l); }
        let mut l = out(&live, b);
        let e = last(b);
        together(&l, &at[bb.stmts.len()], &e);
        e.before(&mut l);
        for (i, s) in bb.stmts.iter().enumerate().rev() {
            let e = Effect::stmt(s);
            together(&l, &at[i + 1], &e);
            e.before(&mut l);
        }
        together(&l, &at[0], &Effect::default());
    }

    // Le résultat du corps devient un registre ordinaire : `_0` sera celui de `poll`.
    let value = body.locals.len() as Local;
    body.locals.push(body.locals[RET as usize]);
    field.push(field[RET as usize]);
    indices(&mut body, &field, Ty::new_usize(it));
    for_places(&mut body, |p| {
        match field.get(p.local as usize).copied().flatten() {
            Some(f) => { p.local = THIS; p.proj.splice(0..0, [Proj::Deref, Proj::Field(None, f)]); }
            None => if p.local == RET { p.local = value },
        }
    });
    // Un registre conservé n'a plus de place dans le cadre.
    for (l, f) in field.iter().enumerate() { if f.is_some() { body.locals[l] = cx.unit(); } }
    let (u32t, bt) = (fields[0], Ty::new_bool(it));
    let at = |f: u32| Place::from(THIS).then(Proj::Deref).then(Proj::Field(None, f));
    let state = |s: u128| Stmt { dest: at(STATE), rv: Rvalue::Use(Operand::Const(Const::Bits(s), u32t)) };
    let clear = |b: &mut Body<'db>, seen: &[bool]| for (b, s) in b.blocks.iter_mut().zip(seen) { if !s { *b = Bb { stmts: vec![], term: Term::Unreachable }; } };
    let push = |b: &mut Body<'db>, stmts, term| { b.blocks.push(Bb { stmts, term }); b.blocks.len() as Block - 1 };
    // Le bloc 0 choisit la suite ; l'ancien change de numéro.
    let shift = |b: &mut Body<'db>| {
        let first = std::mem::replace(&mut b.blocks[0], Bb { stmts: vec![], term: Term::Unreachable });
        let to = b.blocks.len() as Block;
        b.blocks.push(first);
        for b in &mut b.blocks { retarget(&mut b.term, |x| if *x == 0 { *x = to }); }
        to
    };
    let moved = |b: Block, first: Block| if b == 0 { first } else { b };

    let mut drop = body.clone();
    let first = shift(&mut drop);
    let seen = reach(&drop, yields.iter().map(|y| moved(y.2, first)).collect(), false);
    clear(&mut drop, &seen);
    (drop.args, drop.locals[RET as usize], drop.locals[THIS as usize]) = (1, cx.unit(), cx.mk_ptr(me));
    let (done, resume) = (push(&mut drop, vec![], Term::Return), push(&mut drop, vec![], Term::Resume));
    let fresh = push(&mut drop, vec![], Term::Drop { place: at(UPVARS), target: done, unwind: Some(resume) });
    let cases = std::iter::once((0, fresh)).chain(yields.iter().enumerate().map(|(i, y)| (FIRST + i as u128, moved(y.2, first)))).collect();
    drop.blocks[0].term = Term::Switch { op: Operand::Copy(at(STATE)), cases, other: done };

    let mut poll = body;
    let first = shift(&mut poll);
    let seen = reach(&poll, std::iter::once(first).chain(yields.iter().map(|y| moved(y.1, first))).collect(), true);
    clear(&mut poll, &seen);
    let arg = poll.locals[value as usize];
    let result = match field[RET as usize] { Some(f) => Operand::Move(at(f)), None => Operand::Move(value.into()) };
    let result_ty = field[RET as usize].map_or(arg, |f| fields[f as usize]);
    let Some(out) = li.Poll else { bail!("Poll introuvable") };
    poll.locals[RET as usize] = Ty::new_adt(it, out.into(), GenericArgs::new_from_slice(&[result_ty.into()]));
    poll.locals[THIS as usize] = cx.mk_ref(me);
    for (b, bb) in poll.blocks.iter_mut().enumerate() {
        match bb.term {
            Term::Return => bb.stmts.extend([Stmt { dest: RET.into(), rv: Rvalue::Aggregate(Some(VariantId::EnumVariantId(ready)), vec![result.clone()]) }, state(DONE)]),
            Term::Yield { .. } => {
                let Some(i) = yields.iter().position(|y| moved(y.0 as Block, first) as usize == b) else { bail!("suspension inconnue") };
                bb.stmts.extend([Stmt { dest: RET.into(), rv: Rvalue::Aggregate(Some(VariantId::EnumVariantId(pending)), vec![]) }, state(FIRST + i as u128)]);
                bb.term = Term::Return;
            }
            _ => {}
        }
    }
    let was = poll.locals.len() as Local;
    poll.locals.extend([u32t, bt]);
    let dead = push(&mut poll, vec![], Term::Unreachable);
    let mut refuse = |s: u128, check| {
        let no = Stmt { dest: (was + 1).into(), rv: Rvalue::Use(Operand::Const(Const::Bits(0), bt)) };
        push(&mut poll, vec![state(s), no], Term::Assert { cond: Operand::Copy((was + 1).into()), expected: true, check, target: dead, unwind: None, at: Some(id.loc(cx.db).expr) })
    };
    let (again, broken) = (refuse(DONE, Check::Resumed), refuse(BROKEN, Check::ResumedPanic));
    let cases = [(0, first), (DONE, again), (BROKEN, broken)].into_iter().chain(yields.iter().enumerate().map(|(i, y)| (FIRST + i as u128, moved(y.1, first)))).collect();
    poll.blocks[0] = Bb {
        // Vrai jusqu'à preuve du contraire : un panic n'a rien d'autre à noter.
        stmts: vec![Stmt { dest: was.into(), rv: Rvalue::Use(Operand::Copy(at(STATE))) }, state(BROKEN)],
        term: Term::Switch { op: Operand::Copy(was.into()), cases, other: dead },
    };
    Ok(Coroutine { poll, drop, fields, clash })
}

/// Type du futur, dans les paramètres de son corps. `by_move` : celui que donne une fermeture `async` consommée.
pub fn type_of<'db>(cx: &Cx<'db>, id: InternedCoroutineId<'db>, by_move: bool) -> Res<Ty<'db>> {
    let l = id.loc(cx.db);
    let infer = InferenceResult::of(cx.db, l.owner);
    if !by_move { return Ok(cx.norm(infer.expr_ty(l.expr))); }
    called(cx, infer.expr_ty(ExpressionStore::closure_for_coroutine(l.expr)), ClosureKind::FnOnce)
}
/// Futur rendu par une fermeture `async` appelée de cette façon.
pub fn called<'db>(cx: &Cx<'db>, closure: Ty<'db>, kind: ClosureKind) -> Res<Ty<'db>> {
    let TyKind::CoroutineClosure(id, a) = closure.kind() else { bail!("fermeture async attendue") };
    let a = a.as_coroutine_closure();
    let sig = cx.open(a.coroutine_closure_sig().map_bound(|s| s.to_coroutine_given_kind_and_upvars(
        cx.it(), a.parent_args(), cx.it().coroutine_for_closure(id), kind, Region::new_erased(cx.it()), a.tupled_upvars_ty(), a.coroutine_captures_by_ref_ty())));
    Ok(sig)
}

fn retarget(t: &mut Term<'_>, mut f: impl FnMut(&mut Block)) {
    match t {
        Term::Goto(b) => f(b),
        Term::Switch { cases, other, .. } => { cases.iter_mut().for_each(|c| f(&mut c.1)); f(other); }
        Term::Assert { target, unwind, .. } | Term::Drop { target, unwind, .. } | Term::Call { target, unwind, .. } => { f(target); if let Some(u) = unwind { f(u); } }
        Term::Yield { target, drop } => { f(target); f(drop); }
        Term::Return | Term::Resume | Term::Unreachable | Term::Raise(_) => {}
    }
}

/// Un indice doit être un registre du cadre : ceux qui sont conservés dans le futur sont recopiés avant usage.
fn indices<'db>(body: &mut Body<'db>, field: &[Option<u32>], usize_ty: Ty<'db>) {
    let Body { locals, blocks, .. } = body;
    for b in blocks {
        let mut out = vec![];
        let mut copy = |l: &mut Local, out: &mut Vec<Stmt<'db>>| if field.get(*l as usize).copied().flatten().is_some() {
            locals.push(usize_ty);
            let t = locals.len() as Local - 1;
            out.push(Stmt { dest: t.into(), rv: Rvalue::Use(Operand::Copy((*l).into())) });
            *l = t;
        };
        for s in std::mem::take(&mut b.stmts) {
            let mut one = Body { locals: vec![], args: 0, blocks: vec![Bb { stmts: vec![s], term: Term::Unreachable }], same: vec![], keep: false };
            for_places(&mut one, |p| for x in &mut p.proj { if let Proj::Index(l) = x { copy(l, &mut out); } });
            out.append(&mut one.blocks[0].stmts);
        }
        let mut one = Body { locals: vec![], args: 0, blocks: vec![Bb { stmts: vec![], term: std::mem::replace(&mut b.term, Term::Unreachable) }], same: vec![], keep: false };
        for_places(&mut one, |p| for x in &mut p.proj { if let Proj::Index(l) = x { copy(l, &mut out); } });
        if let Term::Assert { check: Check::Bounds(i, n), .. } = &mut one.blocks[0].term { copy(i, &mut out); copy(n, &mut out); }
        b.term = one.blocks.remove(0).term;
        b.stmts = out;
    }
}

/// Le futur d'un type, s'il en est un, et les paramètres de son corps.
pub fn of<'db>(t: Ty<'db>) -> Option<(InternedCoroutineId<'db>, bool, GenericArgs<'db>)> {
    let TyKind::Coroutine(id, a) = t.kind() else { return None };
    let c = a.as_coroutine();
    // `()` : le corps ne vient pas d'une fermeture.
    Some((id.0, matches!(c.kind_ty().kind(), TyKind::Int(_)) && c.kind_ty().to_opt_closure_kind() == Some(ClosureKind::FnOnce), GenericArgs::new_from_slice(c.parent_args())))
}
