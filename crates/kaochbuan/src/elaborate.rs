//! Destructions explicites : `Drop` devient inconditionnel, conditionnel (drapeau) ou partiel.
//!
//! Chaque registre à détruire, et chaque partie déplacée séparément, reçoit un drapeau
//! « initialisé ». Les drapeaux dont la valeur est connue partout disparaissent ensuite.
use std::collections::HashMap;

use hir_def::AdtId;
use hir_ty::next_solver::{GenericArgs, Ty, TyKind};
use rustc_type_ir::inherent::{GenericArgs as _, IntoKind};

use crate::{Res, bail, il::*, ty::Cx};

struct Elab<'a, 'db> {
    cx: &'a Cx<'db>,
    body: &'a mut Body<'db>,
    /// Drapeau de chaque chemin suivi.
    flags: HashMap<Place, Local>,
    bool_ty: Ty<'db>,
    resume: Option<Block>,
}

pub fn run<'db>(cx: &Cx<'db>, body: &mut Body<'db>) -> Res<()> {
    let bool_ty = rustc_type_ir::inherent::Ty::new_bool(cx.it());
    let mut e = Elab { cx, body, flags: HashMap::new(), bool_ty, resume: None };
    let mut dropped: Vec<Local> = e.body.blocks.iter().filter_map(|b| match &b.term { Term::Drop { place, .. } if place.proj.is_empty() => Some(place.local), _ => None }).collect();
    dropped.sort(); dropped.dedup();
    if dropped.is_empty() { return Ok(()); }
    for l in &dropped { e.flag(&(*l).into()); }
    let mut moved = vec![];
    for b in &e.body.blocks {
        for s in &b.stmts { moves(&s.rv, &mut moved); }
        if let Term::Call { args, .. } = &b.term { for a in args { op_move(a, &mut moved); } }
    }
    for p in moved.into_iter().filter(|p| dropped.binary_search(&p.local).is_ok()) {
        if !e.trackable(&p)? { continue; }
        for n in 0..=p.proj.len() { e.flag(&Place { local: p.local, proj: p.proj[..n].to_vec() }); }
    }
    let n = e.body.blocks.len();
    let cleanup = e.cleanup_blocks();
    for b in 0..n { e.rewrite(b, cleanup[b])?; }
    let args = e.body.args as Local;
    let init = e.ordered().into_iter().map(|(p, f)| e.store(f, p.local != RET && p.local <= args)).collect::<Vec<_>>();
    e.body.blocks[0].stmts.splice(0..0, init);
    let flags: Vec<Local> = e.ordered().into_iter().map(|f| f.1).collect();
    fold_flags(e.body, &flags);
    Ok(())
}

fn op_move(o: &Operand<'_>, out: &mut Vec<Place>) { if let Operand::Move(p) = o { out.push(p.clone()); } }
fn moves(rv: &Rvalue<'_>, out: &mut Vec<Place>) {
    match rv {
        Rvalue::Use(o) | Rvalue::Un(_, o) | Rvalue::Cast(_, o) | Rvalue::Union(_, o) | Rvalue::Repeat(o) => op_move(o, out),
        Rvalue::Bin(_, a, b) | Rvalue::Checked(_, a, b) | Rvalue::BytesEq(a, b) => { op_move(a, out); op_move(b, out); }
        Rvalue::Aggregate(_, os) => os.iter().for_each(|o| op_move(o, out)),
        _ => {}
    }
}

impl<'db> Elab<'_, 'db> {
    fn flag(&mut self, p: &Place) {
        if self.flags.contains_key(p) { return; }
        self.body.locals.push(self.bool_ty);
        self.flags.insert(p.clone(), self.body.locals.len() as Local - 1);
    }
    /// Le chemin reste-t-il dans la mémoire possédée par le registre ?
    fn trackable(&self, p: &Place) -> Res<bool> {
        let mut t = self.body.locals[p.local as usize];
        for x in &p.proj {
            match x {
                Proj::Field(..) | Proj::ConstIndex { from_end: false, .. } => {}
                Proj::Deref if t.is_box() => {}
                Proj::Subslice { .. } if t.is_array() => bail!("déplacement d'une partie de tableau"),
                _ => return Ok(false),
            }
            t = self.cx.proj_ty(t, x)?;
        }
        Ok(true)
    }
    /// Drapeaux dans leur ordre de création : le même corps donne toujours le même IL, ce que compare le
    /// rechargement.
    fn ordered(&self) -> Vec<(&Place, Local)> {
        let mut v: Vec<_> = self.flags.iter().map(|(p, f)| (p, *f)).collect();
        v.sort_by_key(|f| f.1);
        v
    }
    fn place_ty(&self, p: &Place) -> Res<Ty<'db>> { p.proj.iter().try_fold(self.body.locals[p.local as usize], |t, x| self.cx.proj_ty(t, x)) }
    fn store(&self, f: Local, v: bool) -> Stmt<'db> { Stmt { dest: f.into(), rv: Rvalue::Use(Operand::Const(Const::Bits(v as u128), self.bool_ty)) } }
    /// Met à jour les drapeaux d'un chemin et de ses parties.
    fn mark(&self, p: &Place, v: bool, out: &mut Vec<Stmt<'db>>) {
        for (q, f) in self.ordered() { if q.local == p.local && q.proj.starts_with(&p.proj) { out.push(self.store(f, v)); } }
    }
    fn cleanup_blocks(&self) -> Vec<bool> {
        let mut c = vec![false; self.body.blocks.len()];
        let mut todo: Vec<Block> = self.body.blocks.iter().filter_map(|b| match &b.term { Term::Drop { unwind, .. } | Term::Call { unwind, .. } | Term::Assert { unwind, .. } => *unwind, _ => None }).collect();
        while let Some(b) = todo.pop() {
            if std::mem::replace(&mut c[b as usize], true) { continue; }
            succ(&self.body.blocks[b as usize].term, |s| todo.push(s));
        }
        c
    }
    fn rewrite(&mut self, b: usize, cleanup: bool) -> Res<()> {
        let stmts = std::mem::take(&mut self.body.blocks[b].stmts);
        let mut out = Vec::with_capacity(stmts.len());
        for s in stmts {
            let mut m = vec![];
            moves(&s.rv, &mut m);
            let dest = s.dest.clone();
            out.push(s);
            for p in m { self.mark(&p, false, &mut out); }
            self.mark(&dest, true, &mut out);
        }
        match self.body.blocks[b].term.clone() {
            Term::Call { args, dest, target, .. } => {
                let mut m = vec![];
                args.iter().for_each(|a| op_move(a, &mut m));
                for p in m { self.mark(&p, false, &mut out); }
                let mut init = vec![];
                self.mark(&dest, true, &mut init);
                // Le bloc cible n'a que cet appel pour prédécesseur ; il a pu être réécrit ou non.
                self.body.blocks[target as usize].stmts.splice(0..0, init);
            }
            Term::Drop { place, target, unwind } if self.flags.contains_key(&place) => {
                let t = self.expand(&place, target, unwind, cleanup)?;
                self.body.blocks[b].term = Term::Goto(t);
            }
            _ => {}
        }
        // Un `Call` précédent a pu poser des drapeaux en tête de ce bloc : on les garde.
        let head = std::mem::take(&mut self.body.blocks[b].stmts);
        self.body.blocks[b].stmts = head.into_iter().chain(out).collect();
        Ok(())
    }
    fn block(&mut self, stmts: Vec<Stmt<'db>>, term: Term<'db>) -> Block { self.body.blocks.push(Bb { stmts, term }); self.body.blocks.len() as Block - 1 }

    /// Construit la destruction de `p` et renvoie son bloc d'entrée.
    fn expand(&mut self, p: &Place, target: Block, unwind: Option<Block>, cleanup: bool) -> Res<Block> {
        let ty = self.place_ty(p)?;
        if !self.cx.needs_drop(ty) { return Ok(target); }
        let Some(&flag) = self.flags.get(p) else { return Ok(self.block(vec![], Term::Drop { place: p.clone(), target, unwind })) };
        let kids: Vec<Proj> = self.ordered().into_iter().map(|f| f.0).filter(|q| q.local == p.local && q.proj.len() == p.proj.len() + 1 && q.proj.starts_with(&p.proj)).map(|q| *q.proj.last().unwrap()).collect();
        let whole = |s: &mut Self| s.block(vec![], Term::Drop { place: p.clone(), target, unwind });
        let inner = if kids.is_empty() { whole(self) } else {
            match ty.kind() {
                _ if ty.is_box() => {
                    // Le contenu d'abord, puis la boîte : `Drop for Box` ne libère que la mémoire.
                    let Some(f) = self.cx.it().lang_items().Drop.and_then(|t| t.trait_items(self.cx.db).method_by_name(&crate::ty::name("drop"))) else { bail!("Drop introuvable") };
                    let free = |s: &mut Self, target, unwind| {
                        let r = s.cx.mk_ref(ty);
                        s.body.locals.push(r);
                        s.body.locals.push(s.cx.unit());
                        let n = s.body.locals.len() as Local;
                        s.block(vec![Stmt { dest: (n - 2).into(), rv: Rvalue::Addr(p.clone()) }],
                            Term::Call { func: Callee::Fn(f, GenericArgs::new_from_slice(&[ty.into()])), args: vec![Operand::Copy((n - 2).into())], dest: (n - 1).into(), target, unwind, at: None })
                    };
                    let next = free(self, target, unwind);
                    let pad = if cleanup { None } else { let u = self.unwind_or_resume(unwind); Some(free(self, u, None)) };
                    self.expand(&p.then(Proj::Deref), next, pad, cleanup)?
                }
                TyKind::Adt(a, _) if let AdtId::EnumId(_) = a.def_id() => {
                    let mut vs: Vec<u32> = kids.iter().filter_map(|k| if let Proj::Field(v, _) = k { *v } else { None }).collect();
                    vs.sort(); vs.dedup();
                    let mut cases = vec![];
                    for v in vs {
                        let n = self.cx.field_count(self.cx.variant(a.def_id(), Some(v))?);
                        cases.push((v as u128, self.ladder((0..n).map(|i| p.then(Proj::Field(Some(v), i))).collect(), target, unwind, cleanup)?));
                    }
                    let other = whole(self);
                    self.body.locals.push(rustc_type_ir::inherent::Ty::new_usize(self.cx.it()));
                    let t = self.body.locals.len() as Local - 1;
                    self.block(vec![Stmt { dest: t.into(), rv: Rvalue::Variant(p.clone()) }], Term::Switch { op: Operand::Copy(t.into()), cases, other })
                }
                k => {
                    let parts: Vec<Proj> = match k {
                        TyKind::Adt(a, _) => (0..self.cx.field_count(self.cx.variant(a.def_id(), None)?)).map(|i| Proj::Field(None, i)).collect(),
                        TyKind::Tuple(t) => (0..t.len() as u32).map(|i| Proj::Field(None, i)).collect(),
                        TyKind::Closure(_, a) => (0..a.as_closure().upvar_tys().len() as u32).map(|i| Proj::Field(None, i)).collect(),
                        TyKind::Array(_, n) => (0..self.cx.len(n)?).map(|offset| Proj::ConstIndex { offset, from_end: false }).collect(),
                        k => bail!("destruction partielle de {k:?}"),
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
        if let Some(u) = u.or(self.resume) { return u; }
        let b = self.block(vec![], Term::Resume);
        self.resume = Some(b);
        b
    }
    /// Détruit chaque partie dans l'ordre ; si l'une panique, les suivantes sont détruites quand même.
    fn ladder(&mut self, parts: Vec<Place>, target: Block, unwind: Option<Block>, cleanup: bool) -> Res<Block> {
        let (mut next, mut pad) = (target, if cleanup { None } else { Some(self.unwind_or_resume(unwind)) });
        for p in parts.iter().rev() {
            next = self.expand(p, next, pad, cleanup)?;
            if let Some(u) = pad { pad = Some(self.expand(p, u, None, true)?); }
        }
        Ok(next)
    }
}

pub fn succ(t: &Term<'_>, mut f: impl FnMut(Block)) {
    match t {
        Term::Goto(b) => f(*b),
        Term::Switch { cases, other, .. } => { cases.iter().for_each(|c| f(c.1)); f(*other); }
        Term::Assert { target, unwind, .. } | Term::Drop { target, unwind, .. } | Term::Call { target, unwind, .. } => { f(*target); if let Some(u) = unwind { f(*u); } }
        Term::Yield { target, drop } => { f(*target); f(*drop); }
        Term::Return | Term::Resume | Term::Unreachable | Term::Raise(_) => {}
    }
}

/// Propage la valeur des drapeaux ; retire ceux dont tous les tests ont une issue connue.
fn fold_flags(body: &mut Body<'_>, flags: &[Local]) {
    let index: HashMap<Local, usize> = flags.iter().enumerate().map(|(i, f)| (*f, i)).collect();
    // Bit 1 : peut être faux ; bit 2 : peut être vrai.
    let mut input: Vec<Option<Vec<u8>>> = vec![None; body.blocks.len()];
    input[0] = Some(vec![1; flags.len()]);
    let mut todo = vec![0u32];
    let step = |b: &Bb<'_>, st: &mut Vec<u8>| for s in &b.stmts {
        if let (Some(i), Rvalue::Use(Operand::Const(Const::Bits(v), _))) = (index.get(&s.dest.local), &s.rv) { st[*i] = if *v == 0 { 1 } else { 2 }; }
    };
    let tested = |t: &Term<'_>| match t { Term::Switch { op: Operand::Copy(p), cases, other } => index.get(&p.local).map(|i| (*i, cases[0].1, *other)), _ => None };
    while let Some(b) = todo.pop() {
        let mut st = input[b as usize].clone().unwrap();
        step(&body.blocks[b as usize], &mut st);
        let mut go = |to: Block, st: &Vec<u8>| {
            let changed = match &mut input[to as usize] {
                Some(old) => { let mut c = false; for (o, n) in old.iter_mut().zip(st) { if *o | n != *o { *o |= n; c = true; } } c }
                e => { *e = Some(st.clone()); true }
            };
            if changed { todo.push(to); }
        };
        match tested(&body.blocks[b as usize].term) {
            Some((i, no, yes)) => {
                let v = st[i];
                if v & 1 != 0 { st[i] = 1; go(no, &st); }
                if v & 2 != 0 { st[i] = 2; go(yes, &st); }
            }
            None => succ(&body.blocks[b as usize].term, |s| go(s, &st)),
        }
    }
    let mut used = vec![false; flags.len()];
    for (b, st) in body.blocks.iter_mut().zip(input) {
        let Some(mut st) = st else { b.stmts.clear(); b.term = Term::Unreachable; continue };
        step(b, &mut st);
        if let Some((i, no, yes)) = tested(&b.term) {
            match st[i] { 1 => b.term = Term::Goto(no), 2 => b.term = Term::Goto(yes), _ => used[i] = true }
        }
    }
    for b in &mut body.blocks { b.stmts.retain(|s| index.get(&s.dest.local).is_none_or(|i| used[*i])); }
}
