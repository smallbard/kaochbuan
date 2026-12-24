//! Optimise le code instancié d'une fonction chaude.
//!
//! On travaille sur les octets du cadre, pas sur les types : intégrer une fonction revient à décaler ses
//! registres. Un registre n'est suivi que si son adresse n'est jamais prise ; tout le reste (tas, registres
//! exposés) est laissé tel quel. Le résultat garde la place des registres d'origine, donc une boucle en cours
//! peut passer dans le nouveau code à son prochain tour (`Ir::roots`).
use crate::{code::*, fast, interp::{arith, convert, get_variant, load}};

#[derive(Clone)]
pub struct Ir<'db> {
    /// Le dernier élément d'un bloc est son saut ; `Assert` peut sortir avant.
    pub blocks: Vec<Vec<Op<'db>>>,
    /// Registres : position et taille, triés.
    locals: Vec<(u32, u32)>,
    frame: usize,
    /// Têtes de boucle du code d'origine, où l'on peut entrer : (instruction d'origine, bloc).
    pub roots: Vec<(u32, u32)>,
    inlined: Vec<&'db Entry<'db>>,
    weight: usize,
}

const SMALL: usize = 50;
const GROWTH: usize = 1500;
const MAX_FRAME: usize = 32 << 10;
/// Au-delà, un registre n'est pas suivi octet par octet.
const MAX_LOCAL: u32 = 256;

/// Accès d'une instruction au cadre.
pub enum A<'a> {
    Read(&'a mut Val, usize),
    ReadAt(&'a mut Lp, usize, usize),
    /// Adresse prise.
    Escape(&'a mut Lp),
    Meta(&'a mut Lp),
    Write(&'a mut Lp, usize),
}

pub fn accesses<'a>(op: &'a mut Op<'_>) -> Vec<A<'a>> {
    use A::*;
    fn all<'a>(args: &'a mut [Val], sizes: &[u32]) -> impl Iterator<Item = A<'a>> { args.iter_mut().zip(sizes.to_vec()).map(|(a, n)| Read(a, n as usize)) }
    match op {
        Op::Copy { d, s, n } => vec![Read(s, *n), Write(d, *n)],
        Op::Addr { d, p, fat } => vec![Escape(p), Write(d, if *fat { 16 } else { 8 })],
        Op::Bin { op, t, u, d, a, b } => vec![Read(a, t.size as usize), Read(b, u.size as usize), Write(d, if op.is_cmp() { 1 } else { t.size as usize })],
        Op::Checked { t, u, d, f, a, b, .. } => vec![Read(a, t.size as usize), Read(b, u.size as usize), Write(d, t.size as usize), Write(f, 1)],
        Op::BytesEq { d, a, b, len } => { let n = if len.is_some() { 8 } else { 16 }; vec![Read(a, n), Read(b, n), Write(d, 1)] }
        Op::Un { t, d, a, .. } => { let n = t.size.max(1) as usize; vec![Read(a, n), Write(d, n)] }
        Op::Conv { from, to, d, a } => vec![Read(a, from.size as usize), Write(d, to.size as usize)],
        Op::Fatten { d, s, .. } => vec![Read(s, 8), Write(d, 16)],
        Op::Repeat { d, s, n, count } => vec![Read(s, *n), Write(d, *n * *count)],
        Op::SetTag { .. } | Op::Loop(_) => unreachable!("retiré par `simplify`"),
        Op::Variant { d, p, tag, size, .. } => vec![ReadAt(p, tag.off, tag.size as usize), Write(d, *size as usize)],
        Op::Len { d, p, .. } => vec![Meta(p), Write(d, 8)],
        Op::Switch { a, t, .. } => vec![Read(a, t.size as usize)],
        Op::Assert { a, .. } => vec![Read(a, 1)],
        Op::Call { args, sizes, d, ret, .. } | Op::Native { args, sizes, d, ret, .. } => all(args, sizes).chain([Write(d, *ret)]).collect(),
        Op::CallPtr { f, args, sizes, d, ret, .. } => std::iter::once(Read(f, 8)).chain(all(args, sizes)).chain([Write(d, *ret)]).collect(),
        Op::CallDyn(y) => {
            let (d, ret, by_value) = (&mut y.d, y.ret, y.by_value);
            let mut v: Vec<A> = all(&mut y.args, &y.sizes).collect();
            if by_value && let Read(Val::P(_), _) = &v[0] { let Read(Val::P(p), _) = v.remove(0) else { unreachable!() }; v.insert(0, Escape(p)); }
            v.push(Write(d, ret));
            v
        }
        Op::DropAt { p, .. } => vec![Escape(p)],
        Op::Catch { args, d, .. } => args.iter_mut().map(|a| Read(a, 8)).chain([Write(d, 4)]).collect(),
        Op::Raise { a, .. } => vec![Read(a, 16)],
        Op::Load { d, p, n } => vec![Read(p, 8), Write(d, *n as usize)],
        Op::Store { p, s, n, .. } => vec![Read(p, 8), Read(s, *n as usize)],
        Op::Jump(_) | Op::Yield | Op::Return | Op::Resume | Op::Unreachable | Op::Trap(_) => vec![],
        Op::Fast { .. } | Op::FastBr { .. } | Op::FastOv { .. } | Op::FastAssert { .. } | Op::Tick(_) | Op::Jit { .. } | Op::Failed => unreachable!("produit par `emit`"),
    }
}

fn kind<'db>(op: &Op<'db>) -> (std::mem::Discriminant<Op<'db>>, u8) { (std::mem::discriminant(op), if let Op::Switch { t, .. } = op { t.size } else { 0 }) }

pub fn is_end(op: &Op<'_>) -> bool {
    matches!(op, Op::Jump(_) | Op::Switch { .. } | Op::Call { .. } | Op::CallPtr { .. } | Op::CallDyn(_) | Op::DropAt { .. } | Op::Catch { .. } | Op::Raise { .. } | Op::Return | Op::Resume | Op::Unreachable | Op::Trap(_))
}
/// Sauts normaux (`false`) et de déroulement (`true`).
pub fn targets(op: &mut Op<'_>, mut f: impl FnMut(&mut u32, bool)) {
    let un = |u: &mut u32, f: &mut dyn FnMut(&mut u32, bool)| if *u != NONE { f(u, true) };
    match op {
        Op::Jump(t) => f(t, false),
        Op::Switch { cases, other, .. } => { cases.iter_mut().for_each(|c| f(&mut c.1, false)); f(other, false); }
        Op::Assert { fail, .. } | Op::FastOv { fail, .. } | Op::FastAssert { fail, .. } => f(fail, true),
        Op::Raise { unwind, .. } => un(unwind, &mut f),
        Op::Call { next, unwind, .. } | Op::CallPtr { next, unwind, .. } | Op::DropAt { next, unwind, .. } => { f(next, false); un(unwind, &mut f); }
        Op::CallDyn(y) => { f(&mut y.next, false); un(&mut y.unwind, &mut f); }
        Op::Catch { next, .. } => f(next, false),
        Op::FastBr { yes, no, .. } => { f(yes, false); f(no, false); }
        _ => {}
    }
}

/// Octets du cadre lus pour calculer l'adresse elle-même.
pub fn base_reads(p: &Lp) -> impl Iterator<Item = (u32, u32)> + '_ {
    let first = match p.steps.first() { Some(Step::Deref) => Some((p.base, 8)), Some(Step::DerefFat) => Some((p.base, 16)), _ => None };
    first.into_iter().chain(p.steps.iter().filter_map(|s| if let Step::Index { local, .. } = s { Some((*local, 8)) } else { None }))
}
fn via_pointer(p: &Lp) -> bool { matches!(p.steps.first(), Some(Step::Deref | Step::DerefFat)) }
pub fn lp_of<'a>(a: &'a A<'_>) -> Option<&'a Lp> {
    match a { A::Read(Val::P(p), _) => Some(p), A::ReadAt(p, ..) | A::Escape(p) | A::Meta(p) | A::Write(p, _) => Some(p), _ => None }
}
/// Le chemin utilise-t-il encore les métadonnées lues au départ ?
fn wants_meta(p: &Lp) -> bool { p.steps.iter().any(|s| matches!(s, Step::FromEnd { .. } | Step::Sub { .. } | Step::DynOff(_))) }

/// Fait passer un chemin sous forme réduite : décalages fusionnés, et intégrés à la base si elle est directe.
fn tidy(base: u32, steps: impl IntoIterator<Item = Step>) -> Option<Lp> {
    let (mut base, mut out): (u32, Vec<Step>) = (base, vec![]);
    for s in steps {
        match (s, out.last_mut()) {
            (Step::Off(0), _) => {}
            (Step::Off(o), None) => base = base.checked_add(u32::try_from(o).ok()?)?,
            (Step::Off(o), Some(Step::Off(p))) => *p = p.wrapping_add(o),
            _ => out.push(s),
        }
    }
    Some(Lp { base, steps: out.into() })
}

pub fn build<'db>(code: &Code<'db>) -> Ir<'db> {
    let block = |pc: u32| code.starts.partition_point(|s| *s <= pc) as u32 - 1;
    let mut roots = vec![];
    let mut blocks: Vec<Vec<Op<'db>>> = vec![];
    for (i, s) in code.starts.iter().enumerate() {
        let end = code.starts.get(i + 1).map_or(code.ops.len(), |e| *e as usize);
        let mut b: Vec<Op<'db>> = vec![];
        for op in &code.ops[*s as usize..end] {
            match op.clone() {
                Op::Loop(t) => { if !roots.iter().any(|r: &(u32, u32)| r.0 == t) { roots.push((t, block(t))); } b.push(Op::Jump(block(t))); }
                // Un discriminant est une constante écrite au bon endroit.
                Op::SetTag { d, tag, variant } => {
                    let bits = match &tag.enc {
                        Enc::Single(_) => None,
                        Enc::Direct(v) => Some(v[variant as usize]),
                        Enc::Niche { untagged, first, start, .. } => (variant != *untagged).then(|| trunc(start.wrapping_add((variant - first) as u128), tag.size)),
                    };
                    if let Some(c) = bits { b.push(Op::Copy { d: at(&d, tag.off), s: Val::C(c), n: tag.size as usize }); }
                }
                Op::Fatten { d, s, meta } => {
                    // La source peut être la destination : l'adresse d'abord, elle garde sa place.
                    b.push(Op::Copy { d: d.clone(), s, n: 8 });
                    b.push(Op::Copy { d: at(&d, 8), s: Val::C(meta as u128), n: 8 });
                }
                mut op => { targets(&mut op, |t, _| *t = block(*t)); b.push(op); }
            }
            if is_end(b.last().unwrap_or(&Op::Return)) && !b.is_empty() { break; }
        }
        if b.last().is_none_or(|o| !is_end(o)) { b.push(Op::Unreachable); }
        blocks.push(b);
    }
    Ir { blocks, locals: code.locals.clone(), frame: code.frame, roots, inlined: vec![], weight: 0 }
}

fn shift(op: &mut Op<'_>, off: u32, blocks: u32) {
    let lp = |p: &mut Lp| { p.base += off; for s in p.steps.iter_mut() { if let Step::Index { local, .. } = s { *local += off; } } };
    for a in accesses(op) {
        match a { A::Read(Val::P(p), _) | A::ReadAt(p, ..) | A::Escape(p) | A::Meta(p) | A::Write(p, _) => lp(p), A::Read(..) => {} }
    }
    targets(op, |t, _| *t += blocks);
}

impl<'db> Ir<'db> {
    /// Taille du chemin normal : les blocs qui ne servent qu'aux paniques ne comptent pas.
    fn size(&mut self) -> usize {
        let mut seen = vec![false; self.blocks.len()];
        let (mut todo, mut n) = (vec![0u32], 0);
        while let Some(b) = todo.pop() {
            if std::mem::replace(&mut seen[b as usize], true) { continue; }
            n += self.blocks[b as usize].len();
            for op in &mut self.blocks[b as usize] { targets(op, |t, u| if !u { todo.push(*t) }); }
        }
        n
    }
    /// Fin du registre qui contient cet octet, et son numéro.
    pub fn local(&self, at: u32) -> Option<(usize, u32)> {
        let i = self.locals.partition_point(|l| l.0 <= at).checked_sub(1)?;
        let (o, n) = self.locals[i];
        (at < o + n).then_some((i, o + n))
    }
    pub fn calls(&self) -> Vec<&'db Entry<'db>> { self.blocks.iter().filter_map(|b| match b.last() { Some(Op::Call { e, .. }) => Some(*e), _ => None }).collect() }

    /// Remplace les appels aux petites fonctions déjà traduites par leur corps.
    pub fn inline(&mut self, keep: &dyn Fn(&Entry<'db>) -> bool) {
        let mut budget = GROWTH;
        for b in 0..self.blocks.len() {
            let Some(Op::Call { e, .. }) = self.blocks[b].last() else { continue };
            let e = *e;
            if keep(e) { continue; }
            let Some(code) = e.code.get() else { continue };
            let Some(sub) = &code.opt else { continue };
            let n = sub.weight;
            let off = self.frame.next_multiple_of(16);
            if n > SMALL || n > budget || code.align > 16 || off + sub.frame > MAX_FRAME { continue; }
            budget -= n;
            let Some(Op::Call { args, sizes, d, next, unwind, ret, .. }) = self.blocks[b].pop() else { unreachable!() };
            for ((v, n), (o, _)) in args.into_iter().zip(sizes).zip(&code.args) {
                if n != 0 { self.blocks[b].push(Op::Copy { d: Lp { base: off as u32 + o, steps: [].into() }, s: v, n: n as usize }); }
            }
            self.locals.extend(sub.locals.iter().map(|(o, n)| (o + off as u32, *n)));
            self.frame = off + sub.frame;
            // La destination est calculée avant l'appel, comme le ferait un vrai appel.
            let d = if d.steps.is_empty() || ret == 0 { d } else {
                let slot = self.frame.next_multiple_of(16) as u32;
                self.locals.push((slot, 8));
                self.frame = slot as usize + 16;
                self.blocks[b].push(Op::Addr { d: Lp { base: slot, steps: [].into() }, p: d, fat: false });
                Lp { base: slot, steps: [Step::Deref].into() }
            };
            let first = self.blocks.len() as u32;
            self.blocks[b].push(Op::Jump(first));
            for src in &sub.blocks {
                let mut out = src.clone();
                for op in &mut out {
                    shift(op, off as u32, first);
                    match op {
                        Op::Raise { unwind: u, .. } | Op::Call { unwind: u, .. } | Op::CallPtr { unwind: u, .. } | Op::DropAt { unwind: u, .. } if *u == NONE => *u = unwind,
                        Op::CallDyn(y) if y.unwind == NONE => y.unwind = unwind,
                        Op::Resume if unwind != NONE => *op = Op::Jump(unwind),
                        _ => {}
                    }
                }
                if let Some(Op::Return) = out.last() {
                    out.pop();
                    if ret != 0 { out.push(Op::Copy { d: d.clone(), s: Val::P(Lp { base: off as u32, steps: [].into() }), n: ret }); }
                    out.push(Op::Jump(next));
                }
                self.blocks.push(out);
            }
            self.inlined.push(e);
            self.inlined.extend(&sub.inlined);
        }
    }

    fn is_root(&self, b: u32) -> bool { b == 0 || self.roots.iter().any(|r| r.1 == b) }

    /// Nombre d'arrivées par bloc (une racine en a toujours une de plus), et ordre de parcours.
    pub fn preds(&mut self) -> (Vec<u32>, Vec<u32>) {
        let mut n = vec![0u32; self.blocks.len()];
        let mut seen = vec![false; self.blocks.len()];
        let mut order = vec![];
        let mut todo: Vec<(u32, Vec<u32>)> = vec![];
        for r in std::iter::once(0).chain(self.roots.iter().map(|r| r.1).collect::<Vec<_>>()) {
            n[r as usize] += 2;
            if std::mem::replace(&mut seen[r as usize], true) { continue; }
            let succ = |s: &mut Self, b: u32, n: &mut Vec<u32>| { let mut v = vec![]; for op in &mut s.blocks[b as usize] { targets(op, |t, u| { n[*t as usize] += if u { 2 } else { 1 }; v.push(*t); }); } v };
            let v = succ(self, r, &mut n);
            todo.push((r, v));
            while let Some((b, v)) = todo.last_mut() {
                match v.pop() {
                    Some(t) => if !std::mem::replace(&mut seen[t as usize], true) { let v = succ(self, t, &mut n); todo.push((t, v)); },
                    None => { order.push(*b); todo.pop(); }
                }
            }
        }
        order.reverse();
        (n, order)
    }

    /// Raccourcit les chaînes de sauts, vide le code mort et fusionne les blocs qui se suivent.
    fn cfg(&mut self) {
        let hop: Vec<u32> = (0..self.blocks.len() as u32).map(|b| {
            let mut t = b;
            for _ in 0..16 { match &self.blocks[t as usize][..] { [Op::Jump(n)] if *n != t => t = *n, _ => break } }
            t
        }).collect();
        for b in &mut self.blocks { for op in b { targets(op, |t, _| *t = hop[*t as usize]); } }
        for r in &mut self.roots { r.1 = hop[r.1 as usize]; }
        let (preds, order) = self.preds();
        let mut live = vec![false; self.blocks.len()];
        for b in &order { live[*b as usize] = true; }
        for (b, l) in self.blocks.iter_mut().zip(&live) { if !l { *b = vec![Op::Unreachable]; } }
        for b in order {
            while let Some(Op::Jump(t)) = self.blocks[b as usize].last() {
                let t = *t;
                if t == b || preds[t as usize] != 1 || self.is_root(t) || !live[t as usize] { break; }
                self.blocks[b as usize].pop();
                let tail = std::mem::replace(&mut self.blocks[t as usize], vec![Op::Unreachable]);
                live[t as usize] = false;
                self.blocks[b as usize].extend(tail);
            }
        }
    }

    /// Recopie un petit bloc de test chez ceux qui y sautent : l'issue y est souvent connue.
    fn split_joins(&mut self, budget: &mut usize) -> bool {
        let before = *budget;
        for b in 0..self.blocks.len() {
            let Some(Op::Jump(t)) = self.blocks[b].last() else { continue };
            let t = *t as usize;
            if t == b || self.blocks[t].len() > 8 || self.blocks[t].len() > *budget || !matches!(self.blocks[t].last(), Some(Op::Switch { .. })) { continue; }
            *budget -= self.blocks[t].len();
            let tail = self.blocks[t].clone();
            self.blocks[b].pop();
            self.blocks[b].extend(tail);
        }
        *budget != before
    }

    /// Registres suivis : leur position dans les ensembles d'octets, ou `NONE`.
    pub fn tracked(&mut self) -> Tracked {
        let mut ok: Vec<bool> = self.locals.iter().map(|l| l.1 <= MAX_LOCAL).collect();
        let mut bad = vec![];
        for b in &mut self.blocks { for op in b { for a in accesses(op) {
            let Some(p) = lp_of(&a) else { continue };
            if !via_pointer(p) && (!p.steps.is_empty() || matches!(a, A::Escape(_))) { bad.push(p.base); }
        } } }
        for p in bad { if let Some((i, _)) = self.local(p) { ok[i] = false; } }
        let mut n = 0;
        let at = self.locals.iter().zip(ok).map(|(l, ok)| if ok { n += l.1; n - l.1 } else { NONE }).collect();
        Tracked { at, words: (n as usize).div_ceil(64) }
    }

    /// Faits connus à l'entrée de chaque bloc : ceux que toutes les arrivées partagent.
    fn facts(&mut self, tr: &Tracked, order: &[u32]) -> Vec<Vec<Fact>> {
        let n = self.blocks.len();
        // Rien de connu à l'entrée, sur une racine, ni après un déroulement, qui peut partir du milieu d'un bloc.
        let mut blank = vec![false; n];
        blank[0] = true;
        for r in &self.roots { blank[r.1 as usize] = true; }
        for b in order { for op in &mut self.blocks[*b as usize] { targets(op, |t, u| if u { blank[*t as usize] = true; }); } }
        // Absent : pas encore atteint, donc sans influence. On part de là et l'on retire des faits.
        let mut input: Vec<Option<Vec<Fact>>> = blank.iter().map(|b| b.then(Vec::new)).collect();
        let mut dirty = vec![true; n];
        for _ in 0..12 {
            let mut again = false;
            for &b in order {
                let b = b as usize;
                if !std::mem::take(&mut dirty[b]) { continue; }
                let Some(v) = input[b].clone() else { continue };
                let mut st = Facts { v };
                let mut last = None;
                for op in &self.blocks[b] {
                    let mut op = op.clone();
                    self.rewrite(&mut op, &st, tr);
                    let Some(mut op) = self.fold(op, &st) else { continue };
                    self.learn(&mut op, &mut st, tr);
                    last = Some(op);
                }
                let mut next = vec![];
                if let Some(op) = &mut last { targets(op, |t, u| if !u { next.push(*t as usize) }); }
                for t in next {
                    if blank[t] { continue; }
                    let changed = match &mut input[t] {
                        None => { input[t] = Some(st.v.clone()); true }
                        Some(old) => { let n = old.len(); old.retain(|f| st.v.contains(f)); old.len() != n }
                    };
                    if changed { dirty[t] = true; again = true; }
                }
            }
            if !again { return input.into_iter().map(Option::unwrap_or_default).collect(); }
        }
        // Pas de point fixe à temps : ne rien supposer reste correct.
        vec![vec![]; n]
    }

    fn forward(&mut self) -> bool {
        let tr = self.tracked();
        let (_, order) = self.preds();
        let mut input = self.facts(&tr, &order);
        let mut changed = false;
        for b in order {
            let mut st = Facts { v: std::mem::take(&mut input[b as usize]) };
            let ops = std::mem::take(&mut self.blocks[b as usize]);
            let mut out = Vec::with_capacity(ops.len());
            for mut op in ops {
                changed |= self.rewrite(&mut op, &st, &tr);
                let before = kind(&op);
                match self.fold(op, &st) { Some(o) => { changed |= kind(&o) != before; op = o; } None => { changed = true; continue } }
                self.learn(&mut op, &mut st, &tr);
                out.push(op);
            }
            self.blocks[b as usize] = out;
        }
        changed
    }

    pub fn is_tracked(&self, tr: &Tracked, at: u32) -> bool { self.local(at).is_some_and(|l| tr.at[l.0] != NONE) }

    /// Remplace les lectures par leur origine connue.
    fn rewrite(&self, op: &mut Op<'db>, st: &Facts, tr: &Tracked) -> bool {
        let mut changed = false;
        // Une fonction native peut écrire son résultat avant d'avoir lu tous ses arguments.
        let guard = match op { Op::Native { d, ret, .. } if d.steps.is_empty() => Some((d.base, *ret as u32)), Op::Repeat { d, n, count, .. } if d.steps.is_empty() => Some((d.base, (*n * *count) as u32)), _ => None };
        for a in accesses(op) {
            let meta = matches!(a, A::Escape(_) | A::Meta(_));
            let (val, n) = match a {
                A::Read(v, n) => {
                    if let Val::P(p) = v { changed |= self.lp(p, st, meta); }
                    (v, n)
                }
                A::ReadAt(p, ..) | A::Escape(p) | A::Meta(p) | A::Write(p, _) => { changed |= self.lp(p, st, meta); continue }
            };
            if let Val::M(p) = val && matches!(n, 1 | 2 | 4 | 8 | 16) { *val = Val::C(unsafe { load(*p, n as u8) }); changed = true; continue; }
            let Val::P(p) = val else { continue };
            if !p.steps.is_empty() || n == 0 || !self.is_tracked(tr, p.base) { continue; }
            let new = match st.find(p.base, n as u32) {
                Some(Src::Slot(s)) if guard.is_none_or(|(d, m)| s + n as u32 <= d || d + m <= s) => Val::P(Lp { base: s, steps: [].into() }),
                Some(Src::C(c)) if n <= 16 => Val::C(trunc(c, n as u8)),
                Some(Src::M(m)) => Val::M(m),
                _ => continue,
            };
            *val = new;
            changed = true;
        }
        changed
    }
    fn lp(&self, p: &mut Lp, st: &Facts, meta: bool) -> bool {
        let mut changed = false;
        for _ in 0..8 {
            let mut steps = p.steps.to_vec();
            let mut base = p.base;
            let mut hit = false;
            if let Some(Step::DerefFat) = steps.first() && !meta && !wants_meta(p) { steps[0] = Step::Deref; hit = true; }
            match steps.first() {
                Some(Step::Deref) => match st.find(base, 8) {
                    Some(Src::Slot(s)) => { base = s; hit = true; }
                    Some(Src::Addr(q)) => { let mut v = q.steps.to_vec(); v.extend_from_slice(&steps[1..]); base = q.base; steps = v; hit = true; }
                    _ => {}
                },
                Some(Step::DerefFat) => if let Some(Src::Slot(s)) = st.find(base, 16) { base = s; hit = true; },
                _ => {}
            }
            for s in &mut steps {
                if let Step::Index { local, stride } = s { match st.find(*local, 8) {
                    Some(Src::Slot(l)) => { *local = l; hit = true; }
                    Some(Src::C(c)) => { *s = Step::Off((c as usize).wrapping_mul(*stride)); hit = true; }
                    _ => {}
                } }
            }
            if !hit { break; }
            let Some(q) = tidy(base, steps) else { break };
            // Une base directe doit rester dans son registre.
            if !via_pointer(&q) && q.base != p.base && self.local(q.base).is_none() { break; }
            if !via_pointer(&q) && !via_pointer(p) && self.local(q.base).map(|l| l.0) != self.local(p.base).map(|l| l.0) { break; }
            *p = q;
            changed = true;
        }
        changed
    }

    /// Calcule ce qui est constant. `None` : l'instruction ne sert à rien.
    fn fold(&self, op: Op<'db>, st: &Facts) -> Option<Op<'db>> {
        let bits = |d: Lp, c: u128, n: usize| Op::Copy { d, s: Val::C(trunc(c, n as u8)), n };
        Some(match op {
            Op::Copy { n: 0, .. } => return None,
            Op::Copy { ref d, s: Val::P(ref s), .. } if d == s => return None,
            Op::Bin { op, t, u, d, a: Val::C(x), b: Val::C(y) } if t.kind != Kind::Fat => bits(d, arith(op, t, x, y, u).0, if op.is_cmp() { 1 } else { t.size as usize }),
            Op::Conv { from, to, d, a: Val::C(x) } => bits(d, convert(from, to, x), to.size as usize),
            Op::Conv { from, to, d, a } if from.kind != Kind::F && to.kind != Kind::F && from.size >= to.size => Op::Copy { d, s: a, n: to.size as usize },
            Op::Addr { d, p, fat } => match (&*p.steps, fat) {
                ([Step::Deref], false) => Op::Copy { d, s: Val::P(Lp { base: p.base, steps: [].into() }), n: 8 },
                ([Step::DerefFat], true) => Op::Copy { d, s: Val::P(Lp { base: p.base, steps: [].into() }), n: 16 },
                _ => Op::Addr { d, p, fat },
            },
            Op::Len { d, fixed: Some(n), .. } => bits(d, n as u128, 8),
            Op::Len { d, p, fixed: None } => match &*p.steps {
                [Step::DerefFat] | [Step::DerefFat, Step::Off(_)] => Op::Copy { d, s: Val::P(Lp { base: p.base + 8, steps: [].into() }), n: 8 },
                _ => Op::Len { d, p, fixed: None },
            },
            Op::Variant { d, p, tag, discr, size } => {
                let value = |v: u32| match &discr { Some(t) => t[v as usize], None => v as u128 };
                let known = match (&tag.enc, p.steps.is_empty()) {
                    (Enc::Single(v), _) => Some(*v),
                    (_, true) => match st.find(p.base + tag.off as u32, tag.size as u32) {
                        Some(Src::C(c)) => { let mut b = vec![0u8; tag.off]; b.extend_from_slice(&c.to_le_bytes()); Some(unsafe { get_variant(b.as_ptr(), &tag) }) }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(v) = known { return Some(bits(d, value(v), size as usize)); }
                match &tag.enc {
                    // Discriminants 0, 1, 2… : le lire suffit.
                    Enc::Direct(t) if t.iter().enumerate().all(|(i, x)| *x == i as u128 && value(i as u32) == *x) && tag.size <= size => {
                        let u = |size| Num { kind: Kind::U, size };
                        Op::Conv { from: u(tag.size), to: u(size), d, a: Val::P(at(&p, tag.off)) }
                    }
                    _ => Op::Variant { d, p, tag, discr, size },
                }
            }
            Op::Switch { a: Val::C(x), t, cases, other } => Op::Jump(cases.iter().find(|c| trunc(c.0, t.size) == trunc(x, t.size)).map_or(other, |c| c.1)),
            Op::Switch { a: Val::P(p), t, cases, other } => {
                if cases.iter().all(|c| c.1 == other) { return Some(Op::Jump(other)); }
                if p.steps.is_empty() && let Some(Src::Zext(s, n)) = st.find(p.base, t.size as u32) {
                    let cases = cases.iter().filter(|c| trunc(c.0, t.size) == trunc(c.0, n)).copied().collect();
                    return Some(Op::Switch { a: Val::P(Lp { base: s, steps: [].into() }), t: Num { kind: Kind::U, size: n }, cases, other });
                }
                Op::Switch { a: Val::P(p), t, cases, other }
            }
            Op::Assert { a: Val::C(x), expected, .. } if (x & 0xff != 0) == expected => return None,
            op => op,
        })
    }

    /// Met à jour ce que l'on sait après l'instruction.
    fn learn(&self, op: &mut Op<'db>, st: &mut Facts, tr: &Tracked) {
        // Copier une adresse connue, c'est la recalculer.
        if let Op::Copy { d, s: Val::P(s), n: 8 } = op && s.steps.is_empty() && let Some(Src::Addr(p)) = st.find(s.base, 8) { *op = Op::Addr { d: d.clone(), p, fat: false }; }
        let mut moved = vec![];
        if let Op::Copy { d, s: Val::P(s), n } = &*op && d.steps.is_empty() && s.steps.is_empty() && self.is_tracked(tr, d.base) {
            // Ce que l'on sait des morceaux de la source vaut pour la copie.
            for f in &st.v { if f.at >= s.base && f.at + f.n <= s.base + *n as u32 && !matches!(f.src, Src::Slot(_)) { moved.push(Fact { at: f.at - s.base + d.base, ..f.clone() }); } }
        }
        for a in accesses(op) { if let A::Write(p, n) = a && p.steps.is_empty() { st.forget(p.base, n as u32); } }
        let clear = |s: u32, n: u32, d: u32, m: u32| s + n <= d || d + m <= s;
        match &*op {
            Op::Copy { d, s, n } if d.steps.is_empty() && self.is_tracked(tr, d.base) => {
                let n = *n as u32;
                match s {
                    Val::P(s) if s.steps.is_empty() && self.is_tracked(tr, s.base) && clear(s.base, n, d.base, n) => st.add(d.base, n, Src::Slot(s.base)),
                    Val::C(c) if n <= 16 => st.add(d.base, n, Src::C(*c)),
                    Val::M(p) => st.add(d.base, n, Src::M(*p)),
                    _ => {}
                }
                for f in moved { if base_of(&f.src).all(|(s, m)| clear(s, m, d.base, n)) { st.v.push(f); } }
            }
            Op::Addr { d, p, fat: false } if d.steps.is_empty() && self.is_tracked(tr, d.base) => {
                let simple = p.steps.is_empty() || matches!(&*p.steps, [Step::Deref] | [Step::Deref, Step::Off(_)]) && self.is_tracked(tr, p.base);
                if simple && base_reads(p).all(|(s, m)| clear(s, m, d.base, 8)) { st.add(d.base, 8, Src::Addr(p.clone())); }
            }
            Op::Conv { from, to, d, a: Val::P(s) } if from.kind == Kind::U && to.kind == Kind::U && d.steps.is_empty() && s.steps.is_empty()
                && self.is_tracked(tr, d.base) && self.is_tracked(tr, s.base) && clear(s.base, from.size as u32, d.base, to.size as u32) => st.add(d.base, to.size as u32, Src::Zext(s.base, from.size)),
            _ => {}
        }
    }

    /// Octets vivants à l'entrée de chaque bloc.
    pub fn liveness(&mut self, tr: &Tracked, ret: usize) -> Vec<Vec<u64>> {
        let (_, order) = self.preds();
        let mut live = vec![vec![0u64; tr.words]; self.blocks.len()];
        loop {
            let mut changed = false;
            for &b in order.iter().rev() {
                let mut ops = std::mem::take(&mut self.blocks[b as usize]);
                let mut l = vec![0u64; tr.words];
                for op in ops.iter_mut().rev() { self.back(op, &mut l, &live, tr, ret); }
                self.blocks[b as usize] = ops;
                if live[b as usize] != l { live[b as usize] = l; changed = true; }
            }
            if !changed { return live; }
        }
    }
    fn bits(&self, tr: &Tracked, at: u32, n: u32, mut f: impl FnMut(usize)) {
        let Some((i, _)) = self.local(at) else { return };
        if tr.at[i] == NONE { return; }
        let (o, size) = self.locals[i];
        for k in at..(at + n).min(o + size) { f((tr.at[i] + k - o) as usize); }
    }
    /// Remonte l'ensemble vivant d'avant à après une instruction.
    pub fn back(&self, op: &mut Op<'db>, l: &mut [u64], live: &[Vec<u64>], tr: &Tracked, ret: usize) {
        let mut pads = vec![];
        targets(op, |t, u| if u { pads.push(*t) } else { l.iter_mut().zip(&live[*t as usize]).for_each(|(a, b)| *a |= b) });
        if let Op::Return = op { self.bits(tr, 0, ret as u32, |i| l[i / 64] |= 1 << (i % 64)); }
        let acc = accesses(op);
        for a in &acc { if let A::Write(p, n) = a && p.steps.is_empty() { self.bits(tr, p.base, *n as u32, |i| l[i / 64] &= !(1 << (i % 64))); } }
        for a in &acc {
            let mut read = |at: u32, n: u32| self.bits(tr, at, n, |i| l[i / 64] |= 1 << (i % 64));
            if let Some(p) = lp_of(a) { for (s, n) in base_reads(p) { read(s, n); } }
            match a { A::Read(Val::P(p), n) if p.steps.is_empty() => read(p.base, *n as u32), A::ReadAt(p, o, n) if p.steps.is_empty() => read(p.base + *o as u32, *n as u32), _ => {} }
        }
        drop(acc);
        // Le déroulement part avant l'écriture du résultat.
        for t in pads { l.iter_mut().zip(&live[t as usize]).for_each(|(a, b)| *a |= b); }
    }
    pub fn any_live(&self, tr: &Tracked, l: &[u64], at: u32, n: u32) -> bool { let mut r = false; self.bits(tr, at, n, |i| r |= l[i / 64] >> (i % 64) & 1 != 0); r }

    /// Retire les écritures jamais lues, et écrit directement à destination ce qui n'est calculé que pour être copié.
    fn backward(&mut self, ret: usize) -> bool {
        let tr = self.tracked();
        let live = self.liveness(&tr, ret);
        let mut changed = false;
        for b in 0..self.blocks.len() {
            let mut ops = std::mem::take(&mut self.blocks[b]);
            // `after[i]` : vivant juste après l'instruction i.
            let mut after = vec![vec![]; ops.len()];
            let mut l = vec![0u64; tr.words];
            let mut keep = vec![true; ops.len()];
            for i in (0..ops.len()).rev() {
                after[i] = l.clone();
                if let Op::Checked { op, t, u, d, f, a, b } = &ops[i] && f.steps.is_empty() && self.is_tracked(&tr, f.base) && !self.any_live(&tr, &l, f.base, 1) {
                    ops[i] = Op::Bin { op: *op, t: *t, u: *u, d: d.clone(), a: a.clone(), b: b.clone() };
                    changed = true;
                }
                let pure = matches!(ops[i], Op::Copy { .. } | Op::Addr { .. } | Op::Bin { .. } | Op::Checked { .. } | Op::BytesEq { .. } | Op::Un { .. } | Op::Conv { .. } | Op::Repeat { .. } | Op::Variant { .. } | Op::Len { .. });
                if pure && accesses(&mut ops[i]).iter().all(|a| !matches!(a, A::Write(p, n) if !p.steps.is_empty() || !self.is_tracked(&tr, p.base) || self.any_live(&tr, &l, p.base, *n as u32))) {
                    keep[i] = false;
                    changed = true;
                    continue;
                }
                self.back(&mut ops[i], &mut l, &live, &tr, ret);
            }
            for j in 0..ops.len() {
                if !keep[j] { continue; }
                let Op::Copy { d, s: Val::P(s), n } = &ops[j] else { continue };
                let (d, s, n) = (d.clone(), s.clone(), *n as u32);
                if !d.steps.is_empty() || !s.steps.is_empty() || !self.is_tracked(&tr, d.base) || !self.is_tracked(&tr, s.base) || self.any_live(&tr, &after[j], s.base, n) || !(s.base + n <= d.base || d.base + n <= s.base) { continue; }
                if let Some(i) = self.definition(&mut ops, &keep, j, s.base, d.base, n, &live, &tr) {
                    for a in accesses(&mut ops[i]) { if let A::Write(p, _) = a && p.base == s.base && p.steps.is_empty() { p.base = d.base; } }
                    keep[j] = false;
                    changed = true;
                    for l in &mut after[i..j] { self.bits(&tr, d.base, n, |k| l[k / 64] |= 1 << (k % 64)); self.bits(&tr, s.base, n, |k| l[k / 64] &= !(1 << (k % 64))); }
                }
            }
            let mut k = keep.iter();
            ops.retain(|_| *k.next().unwrap());
            self.blocks[b] = ops;
        }
        changed
    }
    /// Instruction de ce bloc qui calcule `s`, si elle peut écrire dans `d` à la place.
    #[allow(clippy::too_many_arguments)]
    fn definition(&self, ops: &mut [Op<'db>], keep: &[bool], j: usize, s: u32, d: u32, n: u32, live: &[Vec<u64>], tr: &Tracked) -> Option<usize> {
        let hits = |at: u32, m: u32, x: u32| at < x + n && x < at + m;
        for i in (0..j).rev().filter(|i| keep[*i]) {
            let mut pad = false;
            targets(&mut ops[i], |t, u| pad |= u && (self.any_live(tr, &live[*t as usize], d, n) || self.any_live(tr, &live[*t as usize], s, n)));
            if pad { return None; }
            let careful = matches!(ops[i], Op::Native { .. } | Op::Repeat { .. });
            let (mut found, mut blocked) = (false, false);
            for a in accesses(&mut ops[i]) {
                if let Some(p) = lp_of(&a) { for (x, m) in base_reads(p) { blocked |= hits(x, m, s) || hits(x, m, d) && careful; found |= hits(x, m, d); } }
                match &a {
                    A::Write(p, m) if p.steps.is_empty() => {
                        if p.base == s && *m as u32 == n { found = true; }
                        else { blocked |= hits(p.base, *m as u32, s) || hits(p.base, *m as u32, d); }
                    }
                    A::Read(Val::P(p), m) if p.steps.is_empty() => { blocked |= hits(p.base, *m as u32, s) || careful && hits(p.base, *m as u32, d); found |= hits(p.base, *m as u32, d); }
                    A::ReadAt(p, o, m) if p.steps.is_empty() => { blocked |= hits(p.base + *o as u32, *m as u32, s); found |= hits(p.base + *o as u32, *m as u32, d); }
                    _ => {}
                }
            }
            if blocked { return None; }
            if found {
                // Soit c'est la définition de `s`, soit seulement une lecture de `d`, qui interdit d'aller plus haut.
                let writes = accesses(&mut ops[i]).iter().any(|a| matches!(a, A::Write(p, m) if p.steps.is_empty() && p.base == s && *m as u32 == n));
                return writes.then_some(i);
            }
        }
        None
    }

    pub fn optimize(&mut self, ret: usize) {
        self.cfg();
        let mut budget = 200 + self.size() / 2;
        for _ in 0..32 {
            let a = self.forward();
            self.cfg();
            let b = self.backward(ret);
            let c = self.split_joins(&mut budget);
            self.cfg();
            if !a && !b && !c { break; }
        }
        self.compact();
        self.weight = self.size();
    }

    /// Retire les blocs morts, pour que la taille reflète le vrai code.
    fn compact(&mut self) {
        let (_, mut order) = self.preds();
        order.sort();
        let mut to = vec![NONE; self.blocks.len()];
        for (i, b) in order.iter().enumerate() { to[*b as usize] = i as u32; }
        let mut old = std::mem::take(&mut self.blocks);
        self.blocks = order.iter().map(|b| std::mem::take(&mut old[*b as usize])).collect();
        for b in &mut self.blocks { for op in b { targets(op, |t, _| *t = to[*t as usize]); } }
        for r in &mut self.roots { r.1 = to[r.1 as usize]; }
    }

    /// Choisit les opérations spécialisées et remet les blocs bout à bout.
    pub fn emit(mut self, old: &Code<'db>) -> Code<'db> {
        let kept = self.clone();
        let scratch = self.frame.next_multiple_of(16) as u32;
        self.frame = scratch as usize + 48;
        let tr = self.tracked();
        let live = self.liveness(&tr, old.ret);
        let (_, order) = self.preds();
        let mut starts = vec![NONE; self.blocks.len()];
        let mut placed = vec![];
        // L'exécution commence à la première instruction : le bloc d'entrée passe devant.
        for b in std::iter::once(0).chain(order) {
            let mut b = b;
            while starts[b as usize] == NONE {
                starts[b as usize] = 0;
                placed.push(b);
                match self.blocks[b as usize].last() { Some(Op::Jump(t)) => b = *t, _ => break }
            }
        }
        // Toute boucle passe par un saut vers un bloc déjà parcouru : c'est là que l'on compte les tours.
        let (_, order) = self.preds();
        let mut rank = vec![0; self.blocks.len()];
        for (i, b) in order.iter().enumerate() { rank[*b as usize] = i; }
        let mut heads = vec![false; self.blocks.len()];
        for b in &order { let r = rank[*b as usize]; for op in &mut self.blocks[*b as usize] { targets(op, |t, _| heads[*t as usize] |= rank[*t as usize] <= r); } }
        let mut ops: Vec<Op<'db>> = vec![];
        for (i, b) in placed.iter().enumerate() {
            starts[*b as usize] = ops.len() as u32;
            if heads[*b as usize] { ops.push(Op::Tick(*b)); }
            let mut src = std::mem::take(&mut self.blocks[*b as usize]);
            let mut dead_after = vec![false; src.len()];
            // La condition d'un saut est souvent un booléen qui ne sert qu'à lui.
            let mut l = vec![0u64; tr.words];
            for i in (0..src.len()).rev() {
                if let Op::Switch { a: Val::P(p), .. } | Op::Assert { a: Val::P(p), .. } = &src[i] && p.steps.is_empty() && self.is_tracked(&tr, p.base) {
                    let mut out = l.clone();
                    targets(&mut src[i], |t, _| out.iter_mut().zip(&live[*t as usize]).for_each(|(a, b)| *a |= b));
                    let (Op::Switch { a: Val::P(p), .. } | Op::Assert { a: Val::P(p), .. }) = &src[i] else { unreachable!() };
                    dead_after[i] = !self.any_live(&tr, &out, p.base, 1);
                }
                self.back(&mut src[i], &mut l, &live, &tr, old.ret);
            }
            let next = placed.get(i + 1);
            let mut it = src.into_iter().zip(dead_after).peekable();
            while let Some((op, _)) = it.next() {
                if let Op::Jump(t) = &op && next == Some(t) { continue; }
                let fused = match it.peek() { Some((n, true)) => fast::fuse(&op, n, scratch, &mut ops), _ => false };
                if fused { it.next(); } else { fast::select(op, scratch, &mut ops); }
            }
        }
        for op in &mut ops { targets(op, |t, _| *t = starts[*t as usize]); }
        let osr = self.roots.iter().map(|(pc, b)| (*pc, starts[*b as usize])).collect();
        Code { keep: false,
            ops, frame: self.frame.next_multiple_of(16), align: old.align, args: old.args.clone(), ret: old.ret, name: old.name.clone(),
            starts: vec![], locals: vec![], hits: Default::default(), stale: Default::default(), heads: vec![], addr: Default::default(), jit: Default::default(), entry: Default::default(), osr, inlined: self.inlined, opt: Some(Box::new(kept)),
        }
    }
}

pub struct Tracked { at: Vec<u32>, pub words: usize }

#[derive(Clone, Debug, PartialEq)]
enum Src { Slot(u32), C(u128), M(*const u8), Addr(Lp), Zext(u32, u8) }
#[derive(Clone, Debug, PartialEq)]
struct Fact { at: u32, n: u32, src: Src }
struct Facts { v: Vec<Fact> }

/// Octets du cadre dont dépend cette origine.
fn base_of(s: &Src) -> Box<dyn Iterator<Item = (u32, u32)> + '_> {
    match s { Src::Addr(p) => Box::new(base_reads(p)), Src::Zext(s, n) => Box::new(std::iter::once((*s, *n as u32))), _ => Box::new(std::iter::empty()) }
}

impl Facts {
    fn part(f: &Fact, at: u32, n: u32) -> Option<Src> {
        let o = at - f.at;
        Some(match &f.src {
            Src::Slot(s) => Src::Slot(s + o),
            Src::C(c) => Src::C(trunc(c >> (o * 8), n as u8)),
            Src::M(p) => Src::M(p.wrapping_add(o as usize)),
            s if o == 0 && n == f.n => s.clone(),
            _ => return None,
        })
    }
    /// Origine de ces octets, de préférence une constante ou une adresse.
    fn find(&self, at: u32, n: u32) -> Option<Src> {
        let mut best = None;
        for f in self.v.iter().rev().filter(|f| f.at <= at && at + n <= f.at + f.n) {
            match Self::part(f, at, n) { Some(Src::Slot(s)) => best = best.or(Some(Src::Slot(s))), None => {} s => return s }
        }
        best
    }
    fn add(&mut self, at: u32, n: u32, src: Src) {
        if self.v.len() >= 96 { self.v.remove(0); }
        let f = Fact { at, n, src };
        if !self.v.contains(&f) { self.v.push(f); }
    }
    /// Ces octets viennent de changer.
    fn forget(&mut self, at: u32, n: u32) {
        if n == 0 { return; }
        let mut more = vec![];
        self.v.retain(|f| {
            let cut = |s: u32, m: u32| at < s + m && s < at + n;
            // Trous, relatifs au début du fait, à retirer.
            let mut holes = vec![];
            if cut(f.at, f.n) { holes.push((at.max(f.at) - f.at, (at + n).min(f.at + f.n) - f.at)); }
            if let Src::Slot(s) = f.src && cut(s, f.n) { holes.push((at.max(s) - s, (at + n).min(s + f.n) - s)); }
            if base_of(&f.src).any(|(s, m)| cut(s, m)) { return false; }
            if holes.is_empty() { return true; }
            holes.sort();
            let mut from = 0;
            for (a, b) in holes.into_iter().chain([(f.n, f.n)]) {
                if a > from && let Some(src) = Self::part(f, f.at + from, a - from) { more.push(Fact { at: f.at + from, n: a - from, src }); }
                from = from.max(b);
            }
            false
        });
        self.v.extend(more);
    }
}

pub fn at(d: &Lp, o: usize) -> Lp {
    let mut d = d.clone();
    if d.steps.is_empty() { d.base += o as u32; } else if o != 0 { let mut s = d.steps.to_vec(); if let Some(Step::Off(p)) = s.last_mut() { *p = p.wrapping_add(o); } else { s.push(Step::Off(o)); } d.steps = s.into(); }
    d
}
