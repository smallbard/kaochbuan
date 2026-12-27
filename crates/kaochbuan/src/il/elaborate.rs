//! Explicit drops: `Drop` becomes unconditional, conditional (flag) or partial.
//!
//! Each register to drop, and each part moved separately, receives an "initialized"
//! flag. The flags whose value is known everywhere then disappear.
use std::collections::HashMap;

use hir_def::AdtId;
use hir_ty::next_solver::{GenericArgs, Ty, TyKind};
use rustc_type_ir::inherent::{GenericArgs as _, IntoKind};

use crate::{
    Res, bail,
    il::{ty::Cx, *},
};

struct Elab<'a, 'db> {
    cx: &'a Cx<'db>,
    body: &'a mut Body<'db>,
    /// Flag of each tracked path.
    flags: HashMap<Place, Local>,
    bool_ty: Ty<'db>,
    resume: Option<Block>,
}

pub fn run<'db>(cx: &Cx<'db>, body: &mut Body<'db>) -> Res<()> {
    let bool_ty = rustc_type_ir::inherent::Ty::new_bool(cx.it());
    let mut e = Elab { cx, body, flags: HashMap::new(), bool_ty, resume: None };
    let mut dropped: Vec<Local> = e
        .body
        .blocks
        .iter()
        .filter_map(|b| match &b.term {
            Term::Drop { place, .. } if place.proj.is_empty() => Some(place.local),
            _ => None,
        })
        .collect();
    dropped.sort();
    dropped.dedup();
    if dropped.is_empty() {
        return Ok(());
    }
    for l in &dropped {
        e.flag(&(*l).into());
    }
    let mut moved = vec![];
    for b in &e.body.blocks {
        for s in &b.stmts {
            s.parts(&mut |p| moves(p, &mut moved));
        }
        if let Term::Call { .. } = b.term {
            b.term.parts(&mut |p| moves(p, &mut moved));
        }
    }
    for p in moved.into_iter().filter(|p| dropped.binary_search(&p.local).is_ok()) {
        if !e.trackable(&p)? {
            continue;
        }
        for n in 0..=p.proj.len() {
            e.flag(&Place { local: p.local, proj: p.proj[..n].to_vec() });
        }
    }
    let n = e.body.blocks.len();
    let cleanup = e.cleanup_blocks();
    for b in 0..n {
        e.rewrite(b, cleanup[b])?;
    }
    let args = e.body.args as Local;
    let init = e.ordered().into_iter().map(|(p, f)| e.store(f, p.local != RET && p.local <= args)).collect::<Vec<_>>();
    e.body.blocks[0].stmts.splice(0..0, init);
    let flags: Vec<Local> = e.ordered().into_iter().map(|f| f.1).collect();
    fold_flags(e.body, &flags);
    Ok(())
}

fn moves(p: Part<'_, '_>, out: &mut Vec<Place>) {
    if let Part::Operand(Operand::Move(p)) = p {
        out.push(p.clone());
    }
}

impl<'db> Elab<'_, 'db> {
    fn flag(&mut self, p: &Place) {
        if self.flags.contains_key(p) {
            return;
        }
        self.body.locals.push(self.bool_ty);
        self.flags.insert(p.clone(), self.body.locals.len() as Local - 1);
    }
    /// Does the path stay in the memory owned by the register?
    fn trackable(&self, p: &Place) -> Res<bool> {
        let mut t = self.body.locals[p.local as usize];
        for x in &p.proj {
            match x {
                Proj::Field(..) | Proj::ConstIndex { from_end: false, .. } => {}
                Proj::Deref if t.is_box() => {}
                Proj::Subslice { .. } if t.is_array() => bail!("move out of part of an array"),
                _ => return Ok(false),
            }
            t = self.cx.proj_ty(t, x)?;
        }
        Ok(true)
    }
    /// Flags in their order of creation: the same body always gives the same IL, which is what
    /// reloading compares.
    fn ordered(&self) -> Vec<(&Place, Local)> {
        let mut v: Vec<_> = self.flags.iter().map(|(p, f)| (p, *f)).collect();
        v.sort_by_key(|f| f.1);
        v
    }
    fn place_ty(&self, p: &Place) -> Res<Ty<'db>> {
        p.proj.iter().try_fold(self.body.locals[p.local as usize], |t, x| self.cx.proj_ty(t, x))
    }
    fn store(&self, f: Local, v: bool) -> Stmt<'db> {
        Stmt { dest: f.into(), rv: Rvalue::Use(Operand::Const(Const::Bits(v as u128), self.bool_ty)) }
    }
    /// Updates the flags of a path and of its parts.
    fn mark(&self, p: &Place, v: bool, out: &mut Vec<Stmt<'db>>) {
        for (q, f) in self.ordered() {
            if q.local == p.local && q.proj.starts_with(&p.proj) {
                out.push(self.store(f, v));
            }
        }
    }
    fn cleanup_blocks(&self) -> Vec<bool> {
        let mut c = vec![false; self.body.blocks.len()];
        let mut todo: Vec<Block> = self
            .body
            .blocks
            .iter()
            .filter_map(|b| match &b.term {
                Term::Drop { unwind, .. } | Term::Call { unwind, .. } | Term::Assert { unwind, .. } => *unwind,
                _ => None,
            })
            .collect();
        while let Some(b) = todo.pop() {
            if std::mem::replace(&mut c[b as usize], true) {
                continue;
            }
            self.body.blocks[b as usize].term.targets(&mut |s| todo.push(*s));
        }
        c
    }
    fn rewrite(&mut self, b: usize, cleanup: bool) -> Res<()> {
        let stmts = std::mem::take(&mut self.body.blocks[b].stmts);
        let mut out = Vec::with_capacity(stmts.len());
        for s in stmts {
            let mut m = vec![];
            s.parts(&mut |p| moves(p, &mut m));
            let dest = s.dest.clone();
            out.push(s);
            for p in m {
                self.mark(&p, false, &mut out);
            }
            self.mark(&dest, true, &mut out);
        }
        match self.body.blocks[b].term.clone() {
            ref t @ Term::Call { ref dest, target, .. } => {
                let mut m = vec![];
                t.parts(&mut |p| moves(p, &mut m));
                for p in m {
                    self.mark(&p, false, &mut out);
                }
                let mut init = vec![];
                self.mark(dest, true, &mut init);
                // The target block has only this call as predecessor; it may have been rewritten or not.
                self.body.blocks[target as usize].stmts.splice(0..0, init);
            }
            Term::Drop { place, target, unwind } if self.flags.contains_key(&place) => {
                let t = self.expand(&place, target, unwind, cleanup)?;
                self.body.blocks[b].term = Term::Goto(t);
            }
            _ => {}
        }
        // A previous `Call` may have put flags at the head of this block: they are kept.
        let head = std::mem::take(&mut self.body.blocks[b].stmts);
        self.body.blocks[b].stmts = head.into_iter().chain(out).collect();
        Ok(())
    }
    fn block(&mut self, stmts: Vec<Stmt<'db>>, term: Term<'db>) -> Block {
        self.body.blocks.push(Bb { stmts, term });
        self.body.blocks.len() as Block - 1
    }

    /// Builds the drop of `p` and returns its entry block.
    fn expand(&mut self, p: &Place, target: Block, unwind: Option<Block>, cleanup: bool) -> Res<Block> {
        let ty = self.place_ty(p)?;
        if !self.cx.needs_drop(ty) {
            return Ok(target);
        }
        let Some(&flag) = self.flags.get(p) else {
            return Ok(self.block(vec![], Term::Drop { place: p.clone(), target, unwind }));
        };
        let kids: Vec<Proj> = self
            .ordered()
            .into_iter()
            .map(|f| f.0)
            .filter(|q| q.local == p.local && q.proj.len() == p.proj.len() + 1 && q.proj.starts_with(&p.proj))
            .map(|q| *q.proj.last().unwrap())
            .collect();
        let whole = |s: &mut Self| s.block(vec![], Term::Drop { place: p.clone(), target, unwind });
        let inner = if kids.is_empty() {
            whole(self)
        } else {
            match ty.kind() {
                _ if ty.is_box() => {
                    // The content first, then the box: `Drop for Box` only frees the memory.
                    let Some(f) = self
                        .cx
                        .it()
                        .lang_items()
                        .Drop
                        .and_then(|t| t.trait_items(self.cx.db).method_by_name(&ty::name("drop")))
                    else {
                        bail!("Drop not found")
                    };
                    let free = |s: &mut Self, target, unwind| {
                        let r = s.cx.mk_ref(ty);
                        s.body.locals.push(r);
                        s.body.locals.push(s.cx.unit());
                        let n = s.body.locals.len() as Local;
                        s.block(
                            vec![Stmt { dest: (n - 2).into(), rv: Rvalue::Addr(p.clone()) }],
                            Term::Call {
                                func: Callee::Fn(f, GenericArgs::new_from_slice(&[ty.into()])),
                                args: vec![Operand::Copy((n - 2).into())],
                                dest: (n - 1).into(),
                                target,
                                unwind,
                                at: None,
                            },
                        )
                    };
                    let next = free(self, target, unwind);
                    let pad = if cleanup {
                        None
                    } else {
                        let u = self.unwind_or_resume(unwind);
                        Some(free(self, u, None))
                    };
                    self.expand(&p.then(Proj::Deref), next, pad, cleanup)?
                }
                TyKind::Adt(a, _) if let AdtId::EnumId(_) = a.def_id() => {
                    let mut vs: Vec<u32> =
                        kids.iter().filter_map(|k| if let Proj::Field(v, _) = k { *v } else { None }).collect();
                    vs.sort();
                    vs.dedup();
                    let mut cases = vec![];
                    for v in vs {
                        let n = self.cx.field_count(self.cx.variant(a.def_id(), Some(v))?);
                        cases.push((
                            v as u128,
                            self.ladder(
                                (0..n).map(|i| p.then(Proj::Field(Some(v), i))).collect(),
                                target,
                                unwind,
                                cleanup,
                            )?,
                        ));
                    }
                    let other = whole(self);
                    self.body.locals.push(rustc_type_ir::inherent::Ty::new_usize(self.cx.it()));
                    let t = self.body.locals.len() as Local - 1;
                    self.block(
                        vec![Stmt { dest: t.into(), rv: Rvalue::Variant(p.clone()) }],
                        Term::Switch { op: Operand::Copy(t.into()), cases, other },
                    )
                }
                k => {
                    let parts: Vec<Proj> = match k {
                        TyKind::Adt(a, _) => (0..self.cx.field_count(self.cx.variant(a.def_id(), None)?))
                            .map(|i| Proj::Field(None, i))
                            .collect(),
                        TyKind::Tuple(t) => (0..t.len() as u32).map(|i| Proj::Field(None, i)).collect(),
                        TyKind::Closure(_, a) => {
                            (0..a.as_closure().upvar_tys().len() as u32).map(|i| Proj::Field(None, i)).collect()
                        }
                        TyKind::Array(_, n) => {
                            (0..self.cx.len(n)?).map(|offset| Proj::ConstIndex { offset, from_end: false }).collect()
                        }
                        k => bail!("partial drop of {k:?}"),
                    };
                    self.ladder(parts.into_iter().map(|x| p.then(x)).collect(), target, unwind, cleanup)?
                }
            }
        };
        let clear = self.store(flag, false);
        let b = self.block(vec![clear], Term::Goto(inner));
        Ok(self.block(vec![], Term::Switch { op: Operand::Copy(flag.into()), cases: vec![(0, target)], other: b }))
    }
    fn unwind_or_resume(&mut self, u: Option<Block>) -> Block {
        if let Some(u) = u.or(self.resume) {
            return u;
        }
        let b = self.block(vec![], Term::Resume);
        self.resume = Some(b);
        b
    }
    /// Drops each part in order; if one panics, the following ones are dropped anyway.
    fn ladder(&mut self, parts: Vec<Place>, target: Block, unwind: Option<Block>, cleanup: bool) -> Res<Block> {
        let (mut next, mut pad) = (target, if cleanup { None } else { Some(self.unwind_or_resume(unwind)) });
        for p in parts.iter().rev() {
            next = self.expand(p, next, pad, cleanup)?;
            if let Some(u) = pad {
                pad = Some(self.expand(p, u, None, true)?);
            }
        }
        Ok(next)
    }
}

/// Propagates the value of the flags; removes those whose tests all have a known outcome.
fn fold_flags(body: &mut Body<'_>, flags: &[Local]) {
    let index: HashMap<Local, usize> = flags.iter().enumerate().map(|(i, f)| (*f, i)).collect();
    // Bit 1: can be false; bit 2: can be true.
    let mut input: Vec<Option<Vec<u8>>> = vec![None; body.blocks.len()];
    input[0] = Some(vec![1; flags.len()]);
    let mut todo = vec![0u32];
    let step = |b: &Bb<'_>, st: &mut Vec<u8>| {
        for s in &b.stmts {
            if let (Some(i), Rvalue::Use(Operand::Const(Const::Bits(v), _))) = (index.get(&s.dest.local), &s.rv) {
                st[*i] = if *v == 0 { 1 } else { 2 };
            }
        }
    };
    let tested = |t: &Term<'_>| match t {
        Term::Switch { op: Operand::Copy(p), cases, other } => index.get(&p.local).map(|i| (*i, cases[0].1, *other)),
        _ => None,
    };
    while let Some(b) = todo.pop() {
        let mut st = input[b as usize].clone().unwrap();
        step(&body.blocks[b as usize], &mut st);
        let mut go = |to: Block, st: &Vec<u8>| {
            let changed = match &mut input[to as usize] {
                Some(old) => {
                    let mut c = false;
                    for (o, n) in old.iter_mut().zip(st) {
                        if *o | n != *o {
                            *o |= n;
                            c = true;
                        }
                    }
                    c
                }
                e => {
                    *e = Some(st.clone());
                    true
                }
            };
            if changed {
                todo.push(to);
            }
        };
        match tested(&body.blocks[b as usize].term) {
            Some((i, no, yes)) => {
                let v = st[i];
                if v & 1 != 0 {
                    st[i] = 1;
                    go(no, &st);
                }
                if v & 2 != 0 {
                    st[i] = 2;
                    go(yes, &st);
                }
            }
            None => body.blocks[b as usize].term.targets(&mut |s| go(*s, &st)),
        }
    }
    let mut used = vec![false; flags.len()];
    for (b, st) in body.blocks.iter_mut().zip(input) {
        let Some(mut st) = st else {
            b.stmts.clear();
            b.term = Term::Unreachable;
            continue;
        };
        step(b, &mut st);
        if let Some((i, no, yes)) = tested(&b.term) {
            match st[i] {
                1 => b.term = Term::Goto(no),
                2 => b.term = Term::Goto(yes),
                _ => used[i] = true,
            }
        }
    }
    for b in &mut body.blocks {
        b.stmts.retain(|s| index.get(&s.dest.local).is_none_or(|i| used[*i]));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const X: Local = 1;
    const FLAG: Local = 2;
    /// Folds the flag `_2`; `_1` is an ordinary condition.
    fn folded(
        blocks: impl for<'a> Fn(&dyn Fn(u128) -> Stmt<'a>, &dyn Fn(Local, Block, Block) -> Term<'a>, Ty<'a>) -> Vec<Bb<'a>>,
    ) -> String {
        let db = ide_db::RootDatabase::new(None);
        hir_ty::attach_db(&db, || {
            let ty: Ty<'_> = rustc_type_ir::inherent::Ty::new_bool(hir_ty::next_solver::DbInterner::new_no_crate(&db));
            let set = |v| Stmt { dest: FLAG.into(), rv: Rvalue::Use(Operand::Const(Const::Bits(v), ty)) };
            let test =
                |l: Local, no, yes| Term::Switch { op: Operand::Copy(l.into()), cases: vec![(0, no)], other: yes };
            let mut b =
                Body { locals: vec![ty; 3], args: 1, blocks: blocks(&set, &test, ty), same: vec![], keep: false };
            fold_flags(&mut b, &[FLAG]);
            b.verify("fold_flags", false);
            b.blocks
                .iter()
                .map(|b| {
                    format!(
                        "{:?} {:?}; ",
                        b.stmts.iter().map(|s| format!("{:?} = {:?}", s.dest, s.rv)).collect::<Vec<_>>(),
                        b.term
                    )
                })
                .collect::<String>()
                .replace('"', "")
        })
    }
    fn bb<'a>(stmts: Vec<Stmt<'a>>, term: Term<'a>) -> Bb<'a> {
        Bb { stmts, term }
    }

    #[test]
    fn a_known_flag_disappears() {
        let s = folded(|set, test, _| {
            vec![
                bb(vec![set(1)], Term::Goto(1)),
                bb(vec![], test(FLAG, 3, 2)),
                bb(vec![set(0)], Term::Goto(3)),
                bb(vec![], Term::Return),
            ]
        });
        assert_eq!(s, "[] goto b1; [] goto b2; [] goto b3; [] return; ");
        // Never set: false from the start. What only the other branch reached is erased.
        let s =
            folded(|_, test, _| vec![bb(vec![], test(FLAG, 2, 1)), bb(vec![], Term::Return), bb(vec![], Term::Return)]);
        assert_eq!(s, "[] goto b2; [] unreachable; [] return; ");
    }
    #[test]
    fn an_uncertain_flag_stays() {
        let s = folded(|set, test, _| {
            vec![
                bb(vec![set(0)], test(X, 1, 2)),
                bb(vec![set(1)], Term::Goto(2)),
                bb(vec![], test(FLAG, 4, 3)),
                bb(vec![], test(FLAG, 4, 4)),
                bb(vec![], Term::Return),
            ]
        });
        // Once tested, it is known: the second test disappears.
        assert_eq!(
            s,
            "[_2 = 0] switch _1 [(0, 1)] else b2; [_2 = 1] goto b2; [] switch _2 [(0, 4)] else b3; [] goto b4; [] return; "
        );
    }
    #[test]
    fn a_loop_brings_back_the_other_value() {
        // Known at the first turn only: the value that comes back through the loop counts too.
        let s = folded(|set, test, _| {
            vec![
                bb(vec![set(1)], Term::Goto(1)),
                bb(vec![], test(FLAG, 3, 2)),
                bb(vec![set(0)], Term::Goto(1)),
                bb(vec![], Term::Return),
            ]
        });
        assert_eq!(s, "[_2 = 1] goto b1; [] switch _2 [(0, 3)] else b2; [_2 = 0] goto b1; [] return; ");
    }
}
