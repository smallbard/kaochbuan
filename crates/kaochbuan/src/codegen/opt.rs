//! Optimizes the instantiated code of a hot function.
//!
//! The work is done on the bytes of the frame, not on the types: inlining a function amounts to shifting its
//! registers. A register is tracked only if its address is never taken; everything else (heap, exposed
//! registers) is left as is. The result keeps the place of the original registers, so a loop in progress
//! can move to the new code at its next turn (`Ir::roots`).
use std::collections::HashSet;

use crate::{
    codegen::{bytecode::*, fast, values::*},
    il::{Bin, Un},
};

mod bounds;
mod drops;
mod loops;

/// Size of the largest function copied into its callers: a call costs about 2 ns, as much as ten or so simple
/// instructions. Beyond 200, warming up takes longer for gains that depend on the program.
pub const SMALL: usize = 200;
const GROWTH: usize = 1500;
/// Rounds during which small tests are copied: most functions need fewer than this in all.
const MAX_COPIES: usize = 6;
const MAX_FRAME: usize = 32 << 10;
/// Beyond this, a register is not tracked byte by byte.
const MAX_LOCAL: u32 = 256;

/// Access of an instruction to the frame.
pub enum A<'a> {
    Read(&'a mut Val, usize),
    ReadAt(&'a mut Lp, usize, usize),
    /// Address taken.
    Escape(&'a mut Lp),
    Meta(&'a mut Lp),
    Write(&'a mut Lp, usize),
}

/// Gives each access of an instruction, without building a list: the analyses look at every instruction many times.
pub fn each_access<'a>(op: &'a mut Op<'_>, mut f: impl FnMut(A<'a>)) {
    use A::*;
    fn all<'a>(args: &'a mut [Val], sizes: &[u32], f: &mut impl FnMut(A<'a>)) {
        args.iter_mut().zip(sizes).for_each(|(a, n)| f(Read(a, *n as usize)));
    }
    match op {
        Op::Copy { d, s, n } => {
            f(Read(s, *n));
            f(Write(d, *n));
        }
        Op::Addr { d, p, fat } => {
            f(Escape(p));
            f(Write(d, if *fat { 16 } else { 8 }));
        }
        Op::Bin { op, t, u, d, a, b } => {
            f(Read(a, t.size as usize));
            f(Read(b, u.size as usize));
            f(Write(d, if op.is_cmp() { 1 } else { t.size as usize }));
        }
        Op::Checked { t, u, d, f: over, a, b, .. } => {
            f(Read(a, t.size as usize));
            f(Read(b, u.size as usize));
            f(Write(d, t.size as usize));
            f(Write(over, 1));
        }
        Op::BytesEq { d, a, b, len } => {
            let n = if len.is_some() { 8 } else { 16 };
            f(Read(a, n));
            f(Read(b, n));
            f(Write(d, 1));
        }
        Op::Un { t, d, a, .. } => {
            let n = t.size.max(1) as usize;
            f(Read(a, n));
            f(Write(d, n));
        }
        Op::Conv { from, to, d, a } => {
            f(Read(a, from.size as usize));
            f(Write(d, to.size as usize));
        }
        Op::Fatten { d, s, .. } => {
            f(Read(s, 8));
            f(Write(d, 16));
        }
        Op::Repeat { d, s, n, count } => {
            f(Read(s, *n));
            f(Write(d, *n * *count));
        }
        Op::SetTag { .. } | Op::Loop(_) => unreachable!("removed by `simplify`"),
        Op::Variant { d, p, tag, size, .. } => {
            f(ReadAt(p, tag.off, tag.size as usize));
            f(Write(d, *size as usize));
        }
        Op::Len { d, p, .. } => {
            f(Meta(p));
            f(Write(d, 8));
        }
        Op::Switch { a, t, .. } => f(Read(a, t.size as usize)),
        Op::Assert { a, .. } => f(Read(a, 1)),
        Op::Call { args, sizes, d, ret, .. } | Op::Native { args, sizes, d, ret, .. } => {
            all(args, sizes, &mut f);
            f(Write(d, *ret));
        }
        Op::CallPtr { f: to, args, sizes, d, ret, .. } => {
            f(Read(to, 8));
            all(args, sizes, &mut f);
            f(Write(d, *ret));
        }
        Op::CallDyn(y) => {
            for (i, (a, n)) in y.args.iter_mut().zip(&y.sizes).enumerate() {
                if i == 0 && y.by_value && matches!(a, Val::P(_)) {
                    let Val::P(p) = a else { unreachable!() };
                    f(Escape(p));
                } else {
                    f(Read(a, *n as usize));
                }
            }
            f(Write(&mut y.d, y.ret));
        }
        Op::DropAt { p, .. } => f(Escape(p)),
        Op::Catch { args, d, .. } => {
            args.iter_mut().for_each(|a| f(Read(a, 8)));
            f(Write(d, 4));
        }
        Op::Raise { a, .. } => f(Read(a, 16)),
        Op::Load { d, p, n } => {
            f(Read(p, 8));
            f(Write(d, *n as usize));
        }
        Op::Store { p, s, n, .. } => {
            f(Read(p, 8));
            f(Read(s, *n as usize));
        }
        Op::Jump(_) | Op::Yield | Op::Return | Op::Resume | Op::Unreachable | Op::Trap(_) => {}
        Op::Fast { .. }
        | Op::FastBr { .. }
        | Op::FastOv { .. }
        | Op::FastAssert { .. }
        | Op::Tick(_)
        | Op::Jit { .. }
        | Op::Failed => unreachable!("produced by `emit`"),
    }
}
pub fn accesses<'a>(op: &'a mut Op<'_>) -> Vec<A<'a>> {
    let mut v = vec![];
    each_access(op, |a| v.push(a));
    v
}

fn kind<'db>(op: &Op<'db>) -> (std::mem::Discriminant<Op<'db>>, u8) {
    (std::mem::discriminant(op), if let Op::Switch { t, .. } = op { t.size } else { 0 })
}

pub fn is_end(op: &Op<'_>) -> bool {
    op.nature() == Nature::End
}
/// Normal (`false`) and unwind (`true`) jumps, inside the function.
pub fn targets(op: &mut Op<'_>, mut f: impl FnMut(&mut u32, bool)) {
    op.jumps(&mut |t, why| {
        if *t != NONE {
            f(t, why != Jump::Normal);
        }
    });
}

/// Bytes of the frame read to compute the address itself.
pub fn base_reads(p: &Lp) -> impl Iterator<Item = (u32, u32)> + '_ {
    let first = match p.steps.first() {
        Some(Step::Deref) => Some((p.base, 8)),
        Some(Step::DerefFat) => Some((p.base, 16)),
        _ => None,
    };
    first
        .into_iter()
        .chain(p.steps.iter().filter_map(|s| if let Step::Index { local, .. } = s { Some((*local, 8)) } else { None }))
}
fn via_pointer(p: &Lp) -> bool {
    matches!(p.steps.first(), Some(Step::Deref | Step::DerefFat))
}
pub fn lp_of<'a>(a: &'a A<'_>) -> Option<&'a Lp> {
    match a {
        A::Read(Val::P(p), _) => Some(p),
        A::ReadAt(p, ..) | A::Escape(p) | A::Meta(p) | A::Write(p, _) => Some(p),
        _ => None,
    }
}
/// Does the path still use the metadata read at the start?
fn wants_meta(p: &Lp) -> bool {
    p.steps.iter().any(|s| matches!(s, Step::FromEnd { .. } | Step::Sub { .. } | Step::DynOff(_)))
}

/// Puts a path in reduced form: offsets merged, and folded into the base if it is direct.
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
                Op::Loop(t) => {
                    if !roots.iter().any(|r: &(u32, u32)| r.0 == t) {
                        roots.push((t, block(t)));
                    }
                    b.push(Op::Jump(block(t)));
                }
                // A discriminant is a constant written at the right place.
                Op::SetTag { d, tag, variant } => {
                    let bits = match &tag.enc {
                        Enc::Single(_) => None,
                        Enc::Direct(v) => Some(v[variant as usize]),
                        Enc::Niche { untagged, first, start, .. } => (variant != *untagged)
                            .then(|| trunc(start.wrapping_add((variant - first) as u128), tag.size)),
                    };
                    if let Some(c) = bits {
                        b.push(Op::Copy { d: at(&d, tag.off), s: Val::c(c), n: tag.size as usize });
                    }
                }
                Op::Fatten { d, s, meta } => {
                    // The source can be the destination: the address first, it keeps its place.
                    b.push(Op::Copy { d: d.clone(), s, n: 8 });
                    b.push(Op::Copy { d: at(&d, 8), s: Val::c(meta as u128), n: 8 });
                }
                mut op => {
                    targets(&mut op, |t, _| *t = block(*t));
                    b.push(op);
                }
            }
            if is_end(b.last().unwrap_or(&Op::Return)) && !b.is_empty() {
                break;
            }
        }
        if b.last().is_none_or(|o| !is_end(o)) {
            b.push(Op::Unreachable);
        }
        blocks.push(b);
    }
    Ir { blocks, locals: code.locals.clone(), frame: code.frame, roots, inlined: vec![], weight: 0 }
}

fn find_local(locals: &[(u32, u32)], at: u32) -> Option<usize> {
    let i = locals.partition_point(|l| l.0 <= at).checked_sub(1)?;
    (at < locals[i].0 + locals[i].1).then_some(i)
}

fn shift(op: &mut Op<'_>, off: u32, blocks: u32) {
    let lp = |p: &mut Lp| {
        p.base += off;
        for s in p.steps.iter_mut() {
            if let Step::Index { local, .. } = s {
                *local += off;
            }
        }
    };
    for a in accesses(op) {
        match a {
            A::Read(Val::P(p), _) | A::ReadAt(p, ..) | A::Escape(p) | A::Meta(p) | A::Write(p, _) => lp(p),
            A::Read(..) => {}
        }
    }
    targets(op, |t, _| *t += blocks);
}

impl<'db> Ir<'db> {
    /// Size of the normal path: the blocks used only for panics do not count.
    fn size(&mut self) -> usize {
        let mut seen = vec![false; self.blocks.len()];
        let (mut todo, mut n) = (vec![0u32], 0);
        while let Some(b) = todo.pop() {
            if std::mem::replace(&mut seen[b as usize], true) {
                continue;
            }
            n += self.blocks[b as usize].len();
            for op in &mut self.blocks[b as usize] {
                targets(op, |t, u| {
                    if !u {
                        todo.push(*t);
                    }
                });
            }
        }
        n
    }
    /// End of the register that contains this byte, and its number.
    pub fn local(&self, at: u32) -> Option<(usize, u32)> {
        find_local(&self.locals, at).map(|i| (i, self.locals[i].0 + self.locals[i].1))
    }
    pub fn calls(&self) -> Vec<&'db Entry<'db>> {
        self.blocks
            .iter()
            .filter_map(|b| match b.last() {
                Some(Op::Call { e, .. }) => Some(*e),
                _ => None,
            })
            .collect()
    }

    /// Replaces the calls to small functions already translated by their body.
    pub fn inline(&mut self, keep: &dyn Fn(&Entry<'db>) -> bool) {
        let mut budget = GROWTH;
        // A function with a large array can also take in small ones.
        let room = MAX_FRAME.max(self.frame + MAX_FRAME / 2);
        for b in 0..self.blocks.len() {
            let Some(Op::Call { e, .. }) = self.blocks[b].last() else { continue };
            let e = *e;
            if keep(e) {
                continue;
            }
            let Some(code) = e.code() else { continue };
            let Some(sub) = &code.opt else { continue };
            let n = sub.weight;
            let off = self.frame.next_multiple_of(16);
            if n > SMALL || n > budget || code.align > 16 || off + sub.frame > room {
                continue;
            }
            budget -= n;
            let Some(Op::Call { args, sizes, d, next, unwind, ret, .. }) = self.blocks[b].pop() else { unreachable!() };
            for ((v, n), (o, _)) in args.into_iter().zip(sizes).zip(&code.args) {
                if n != 0 {
                    self.blocks[b].push(Op::Copy {
                        d: Lp { base: off as u32 + o, steps: [].into() },
                        s: v,
                        n: n as usize,
                    });
                }
            }
            self.locals.extend(sub.locals.iter().map(|(o, n)| (o + off as u32, *n)));
            self.frame = off + sub.frame;
            // The destination is computed before the call, as a real call would do.
            let d = if d.steps.is_empty() || ret == 0 {
                d
            } else {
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
                    op.jumps(&mut |t, why| {
                        if why == Jump::Unwind && *t == NONE {
                            *t = unwind;
                        }
                    });
                    if let Op::Resume = op
                        && unwind != NONE
                    {
                        *op = Op::Jump(unwind);
                    }
                }
                if let Some(Op::Return) = out.last() {
                    out.pop();
                    if ret != 0 {
                        out.push(Op::Copy {
                            d: d.clone(),
                            s: Val::P(Lp { base: off as u32, steps: [].into() }),
                            n: ret,
                        });
                    }
                    out.push(Op::Jump(next));
                }
                self.blocks.push(out);
            }
            self.inlined.push(e);
            self.inlined.extend(&sub.inlined);
        }
    }

    fn is_root(&self, b: u32) -> bool {
        b == 0 || self.roots.iter().any(|r| r.1 == b)
    }

    /// Number of arrivals per block (a root always has one more), and traversal order.
    pub fn preds(&mut self) -> (Vec<u32>, Vec<u32>) {
        let mut n = vec![0u32; self.blocks.len()];
        let mut seen = vec![false; self.blocks.len()];
        let mut order = vec![];
        let mut todo: Vec<(u32, Vec<u32>)> = vec![];
        for r in std::iter::once(0).chain(self.roots.iter().map(|r| r.1).collect::<Vec<_>>()) {
            n[r as usize] += 2;
            if std::mem::replace(&mut seen[r as usize], true) {
                continue;
            }
            let succ = |s: &mut Self, b: u32, n: &mut Vec<u32>| {
                let mut v = vec![];
                for op in &mut s.blocks[b as usize] {
                    targets(op, |t, u| {
                        n[*t as usize] += if u { 2 } else { 1 };
                        v.push(*t);
                    });
                }
                v
            };
            let v = succ(self, r, &mut n);
            todo.push((r, v));
            while let Some((b, v)) = todo.last_mut() {
                match v.pop() {
                    Some(t) => {
                        if !std::mem::replace(&mut seen[t as usize], true) {
                            let v = succ(self, t, &mut n);
                            todo.push((t, v));
                        }
                    }
                    None => {
                        order.push(*b);
                        todo.pop();
                    }
                }
            }
        }
        order.reverse();
        (n, order)
    }

    /// Shortens the chains of jumps, empties dead code and merges the blocks that follow each other.
    fn cfg(&mut self) {
        let hop: Vec<u32> = (0..self.blocks.len() as u32)
            .map(|b| {
                let mut t = b;
                for _ in 0..16 {
                    match &self.blocks[t as usize][..] {
                        [Op::Jump(n)] if *n != t => t = *n,
                        _ => break,
                    }
                }
                t
            })
            .collect();
        for b in &mut self.blocks {
            for op in b {
                targets(op, |t, _| *t = hop[*t as usize]);
            }
        }
        for r in &mut self.roots {
            r.1 = hop[r.1 as usize];
        }
        let (preds, order) = self.preds();
        let mut live = vec![false; self.blocks.len()];
        for b in &order {
            live[*b as usize] = true;
        }
        for (b, l) in self.blocks.iter_mut().zip(&live) {
            if !l && !matches!(b[..], [Op::Unreachable]) {
                *b = vec![Op::Unreachable];
            }
        }
        for b in order {
            while let Some(Op::Jump(t)) = self.blocks[b as usize].last() {
                let t = *t;
                if t == b || preds[t as usize] != 1 || self.is_root(t) || !live[t as usize] {
                    break;
                }
                self.blocks[b as usize].pop();
                let tail = std::mem::replace(&mut self.blocks[t as usize], vec![Op::Unreachable]);
                live[t as usize] = false;
                self.blocks[b as usize].extend(tail);
            }
        }
    }

    /// Copies a small test block into those that jump to it: the outcome is often known there.
    fn split_joins(&mut self, budget: &mut usize) -> bool {
        let before = *budget;
        for b in 0..self.blocks.len() {
            let Some(Op::Jump(t)) = self.blocks[b].last() else { continue };
            let t = *t as usize;
            if t == b
                || self.blocks[t].len() > 8
                || self.blocks[t].len() > *budget
                || !matches!(self.blocks[t].last(), Some(Op::Switch { .. }))
            {
                continue;
            }
            *budget -= self.blocks[t].len();
            let tail = self.blocks[t].clone();
            self.blocks[b].pop();
            self.blocks[b].extend(tail);
        }
        *budget != before
    }

    /// Tracked registers: their position in the byte sets, or `NONE`.
    pub fn tracked(&mut self) -> Tracked {
        self.tracked_but(false)
    }
    /// `drops`: as if no `drop` received an address.
    fn tracked_but(&mut self, drops: bool) -> Tracked {
        // `None`: never named. Inlining leaves many of those, and each one would make every set longer.
        let mut ok: Vec<Option<bool>> = vec![None; self.locals.len()];
        let locals = &self.locals;
        let mut note = |at: u32, good: bool| {
            if let Some(i) = find_local(locals, at) {
                ok[i] = Some(ok[i].unwrap_or(locals[i].1 <= MAX_LOCAL) && good);
            }
        };
        // The result.
        note(0, true);
        for b in &mut self.blocks {
            for op in b {
                if drops && matches!(op, Op::DropAt { p, .. } if p.steps.is_empty()) {
                    continue;
                }
                each_access(op, |a| {
                    let Some(p) = lp_of(&a) else { return };
                    note(p.base, via_pointer(p) || p.steps.is_empty() && !matches!(a, A::Escape(_)));
                    base_reads(p).for_each(|(s, _)| note(s, true));
                });
            }
        }
        let mut n = 0;
        let at = self
            .locals
            .iter()
            .zip(ok)
            .map(|(l, ok)| {
                if ok == Some(true) {
                    n += l.1;
                    n - l.1
                } else {
                    NONE
                }
            })
            .collect();
        Tracked { at, words: (n as usize).div_ceil(64) }
    }

    /// Places tested several times, or copied and tested: only there does a test teach something useful.
    fn asked(&mut self) -> HashSet<u32> {
        let (mut once, mut out) = (HashSet::new(), HashSet::new());
        for op in self.blocks.iter().flatten() {
            let at = match op {
                Op::Switch { a: Val::P(p), .. } if p.steps.is_empty() => p.base,
                Op::Variant { p, tag, .. } if p.steps.is_empty() => p.base + tag.off as u32,
                Op::Copy { s: Val::P(p), n: 1..=8, .. } if p.steps.is_empty() => p.base,
                _ => continue,
            };
            if !once.insert(at) {
                out.insert(at);
            }
        }
        out
    }
    /// Simplifies each block with the facts known at its entry: those that all arrivals share. `None`: not reached by a
    /// normal jump, or no fixed point in time. Otherwise the new block, and whether it is different.
    fn facts(&mut self, tr: &Tracked, order: &[u32], top: u128) -> Vec<Option<(Vec<Op<'db>>, bool)>> {
        let n = self.blocks.len();
        // Nothing known at the entry, on a root, or after an unwind, which can start from the middle of a block.
        let mut blank = vec![false; n];
        blank[0] = true;
        for r in &self.roots {
            blank[r.1 as usize] = true;
        }
        for b in order {
            for op in &mut self.blocks[*b as usize] {
                targets(op, |t, u| {
                    if u {
                        blank[*t as usize] = true;
                    }
                });
            }
        }
        // Absent: not reached yet, hence without influence. We start from there and remove facts.
        let mut input: Vec<Option<Vec<Fact>>> = blank.iter().map(|b| b.then(Vec::new)).collect();
        let mut dirty = vec![true; n];
        let limits = self.limits();
        // The last look at a block started from its final facts: its result is the right one.
        let mut done: Vec<Option<(Vec<Op<'db>>, bool)>> = vec![None; n];
        let asked = self.asked();
        for _ in 0..16 {
            let mut again = false;
            for &b in order {
                let b = b as usize;
                if !std::mem::take(&mut dirty[b]) {
                    continue;
                }
                let Some(v) = input[b].clone() else { continue };
                let mut st = Facts { v, top };
                let (mut out, changed) = self.simplify(self.blocks[b].iter().cloned(), &mut st, tr);
                // Even an instruction removed at the end leaves the jump of the last one kept.
                let next = out.last_mut().map_or(vec![], |op| st.after(op, &asked));
                done[b] = Some((out, changed));
                let common = st.v.len();
                for (t, more) in next {
                    if blank[t] {
                        continue;
                    }
                    let v = match &more {
                        bounds::More::All(v) => v,
                        bounds::More::Add(v) => {
                            st.v.truncate(common);
                            st.v.extend_from_slice(v);
                            &st.v
                        }
                    };
                    let changed = match &mut input[t] {
                        None => {
                            // The jump has already used the comparisons.
                            input[t] = Some(v.iter().filter(|f| !matches!(f.src, Src::Test { .. })).cloned().collect());
                            true
                        }
                        Some(old) => bounds::meet(old, v, &limits),
                    };
                    if changed {
                        dirty[t] = true;
                        again = true;
                    }
                }
            }
            if !again {
                return done;
            }
        }
        // No fixed point in time: assuming nothing remains correct.
        vec![None; n]
    }

    /// Goes through the instructions of a block, updating what is known. True if something changed.
    fn simplify(&self, ops: impl Iterator<Item = Op<'db>>, st: &mut Facts, tr: &Tracked) -> (Vec<Op<'db>>, bool) {
        let (mut out, mut changed) = (Vec::with_capacity(ops.size_hint().0), false);
        for mut op in ops {
            changed |= self.rewrite(&mut op, st, tr);
            let before = kind(&op);
            let Some(mut op) = self.fold(op, st) else {
                changed = true;
                continue;
            };
            changed |= kind(&op) != before;
            self.learn(&mut op, st, tr);
            out.push(op);
        }
        (out, changed)
    }
    fn forward(&mut self) -> bool {
        let tr = self.tracked();
        let (_, order) = self.preds();
        let top = self.limits().last().copied().unwrap_or(0);
        let mut done = self.facts(&tr, &order, top);
        let mut changed = false;
        for b in order {
            let b = b as usize;
            let (ops, different) = done[b].take().unwrap_or_else(|| {
                let ops = std::mem::take(&mut self.blocks[b]);
                self.simplify(ops.into_iter(), &mut Facts { v: vec![], top }, &tr)
            });
            changed |= different;
            self.blocks[b] = ops;
        }
        changed
    }

    pub fn is_tracked(&self, tr: &Tracked, at: u32) -> bool {
        self.local(at).is_some_and(|l| tr.at[l.0] != NONE)
    }

    /// Replaces the reads by their known origin.
    fn rewrite(&self, op: &mut Op<'db>, st: &Facts, tr: &Tracked) -> bool {
        let mut changed = false;
        // A native function can write its result before having read all its arguments.
        let guard = match op {
            Op::Native { d, ret, .. } if d.steps.is_empty() => Some((d.base, *ret as u32)),
            Op::Repeat { d, n, count, .. } if d.steps.is_empty() => Some((d.base, (*n * *count) as u32)),
            _ => None,
        };
        each_access(op, |a| {
            let meta = matches!(a, A::Escape(_) | A::Meta(_));
            let (val, n) = match a {
                A::Read(v, n) => {
                    if let Val::P(p) = v {
                        changed |= self.lp(p, st, meta);
                    }
                    (v, n)
                }
                A::ReadAt(p, ..) | A::Escape(p) | A::Meta(p) | A::Write(p, _) => {
                    changed |= self.lp(p, st, meta);
                    return;
                }
            };
            if let Val::M(p) = val
                && matches!(n, 1 | 2 | 4 | 8 | 16)
            {
                *val = Val::c(unsafe { load(*p, n as u8) });
                changed = true;
                return;
            }
            let Val::P(p) = val else { return };
            if !p.steps.is_empty() || n == 0 || !self.is_tracked(tr, p.base) {
                return;
            }
            let new = match st.find(p.base, n as u32) {
                Some(Src::Slot(s)) if guard.is_none_or(|(d, m)| s + n as u32 <= d || d + m <= s) => {
                    Val::P(Lp { base: s, steps: [].into() })
                }
                Some(Src::C(c)) if n <= 16 => Val::c(trunc(c, n as u8)),
                Some(Src::M(m)) => Val::M(m),
                _ => return,
            };
            *val = new;
            changed = true;
        });
        changed
    }
    fn lp(&self, p: &mut Lp, st: &Facts, meta: bool) -> bool {
        let mut changed = false;
        for _ in 0..8 {
            if p.steps.is_empty() {
                break;
            }
            let mut steps = p.steps.to_vec();
            let mut base = p.base;
            let mut hit = false;
            if let Some(Step::DerefFat) = steps.first()
                && !meta
                && !wants_meta(p)
            {
                steps[0] = Step::Deref;
                hit = true;
            }
            match steps.first() {
                Some(Step::Deref) => match st.find(base, 8) {
                    Some(Src::Slot(s)) => {
                        base = s;
                        hit = true;
                    }
                    Some(Src::Addr(q)) => {
                        let mut v = q.steps.to_vec();
                        v.extend_from_slice(&steps[1..]);
                        base = q.base;
                        steps = v;
                        hit = true;
                    }
                    _ => {}
                },
                Some(Step::DerefFat) => {
                    if let Some(Src::Slot(s)) = st.find(base, 16) {
                        base = s;
                        hit = true;
                    }
                }
                _ => {}
            }
            for s in &mut steps {
                if let Step::Index { local, stride } = s {
                    match st.find(*local, 8) {
                        Some(Src::Slot(l)) => {
                            *local = l;
                            hit = true;
                        }
                        Some(Src::C(c)) => {
                            *s = Step::Off((c as usize).wrapping_mul(*stride));
                            hit = true;
                        }
                        _ => {}
                    }
                }
            }
            if !hit {
                break;
            }
            let Some(q) = tidy(base, steps) else { break };
            // A direct base must stay in its register.
            if !via_pointer(&q) && q.base != p.base && self.local(q.base).is_none() {
                break;
            }
            if !via_pointer(&q) && !via_pointer(p) && self.local(q.base).map(|l| l.0) != self.local(p.base).map(|l| l.0)
            {
                break;
            }
            *p = q;
            changed = true;
        }
        changed
    }

    /// Computes what is constant. `None`: the instruction is useless.
    fn fold(&self, op: Op<'db>, st: &Facts) -> Option<Op<'db>> {
        let bits = |d: Lp, c: u128, n: usize| Op::Copy { d, s: Val::c(trunc(c, n as u8)), n };
        Some(match op {
            Op::Copy { n: 0, .. } => return None,
            Op::Copy { ref d, s: Val::P(ref s), .. } if d == s => return None,
            Op::Bin { op, t, u, d, a: Val::C(x), b: Val::C(y) } if t.kind != Kind::Fat => {
                bits(d, arith(op, t, x.get(), y.get(), u).0, if op.is_cmp() { 1 } else { t.size as usize })
            }
            Op::Bin { op, t, d, a, b, .. } if let Some(yes) = st.settled(op, t, &a, &b) => bits(d, yes as u128, 1),
            Op::Bin { op, t, u, d, a, b } if matches!(t.kind, Kind::U | Kind::I) => match simpler(op, t, u, &a, &b) {
                Some(s) => Op::Copy { d, s, n: if op.is_cmp() { 1 } else { t.size as usize } },
                None => Op::Bin { op, t, u, d, a, b },
            },
            Op::Un { op, t, d, a: Val::C(x) } => {
                let (x, n) = (x.get(), t.size.max(1));
                let v = match (op, t.kind, t.size) {
                    (_, _, 0) => x ^ 1,
                    (Un::Not, ..) => !x,
                    (Un::Neg, Kind::F, n) => x ^ 1 << (n as u32 * 8 - 1),
                    (Un::Neg, ..) => x.wrapping_neg(),
                };
                bits(d, v, n as usize)
            }
            // Computed once and for all, by the closure itself.
            Op::Native { ref f, ref args, ref d, ret, direct: Some(Direct::Int(..)), .. }
                if ret <= 16 && args.iter().all(|a| matches!(a, Val::C(_))) =>
            {
                let (d, mut r) = (d.clone(), 0u128);
                let mut vals: Vec<u128> = args.iter().map(|a| if let Val::C(c) = a { c.get() } else { 0 }).collect();
                let at: Vec<*mut u8> = vals.iter_mut().map(|v| (v as *mut u128).cast()).collect();
                match f(&at, (&raw mut r).cast()) {
                    Ok(()) => bits(d, r, ret),
                    Err(_) => op,
                }
            }
            Op::Conv { from, to, d, a: Val::C(x) } => bits(d, convert(from, to, x.get()), to.size as usize),
            Op::Conv { from, to, d, a } if from.kind != Kind::F && to.kind != Kind::F && from.size >= to.size => {
                Op::Copy { d, s: a, n: to.size as usize }
            }
            Op::Addr { d, p, fat } => match (&*p.steps, fat) {
                ([Step::Deref], false) => Op::Copy { d, s: Val::P(Lp { base: p.base, steps: [].into() }), n: 8 },
                ([Step::DerefFat], true) => Op::Copy { d, s: Val::P(Lp { base: p.base, steps: [].into() }), n: 16 },
                _ => Op::Addr { d, p, fat },
            },
            Op::Len { d, fixed: Some(n), .. } => bits(d, n as u128, 8),
            Op::Len { d, p, fixed: None } => match &*p.steps {
                [Step::DerefFat] | [Step::DerefFat, Step::Off(_)] => {
                    Op::Copy { d, s: Val::P(Lp { base: p.base + 8, steps: [].into() }), n: 8 }
                }
                _ => Op::Len { d, p, fixed: None },
            },
            Op::Variant { d, p, tag, discr, size } => {
                let value = |v: u32| match &discr {
                    Some(t) => t[v as usize],
                    None => v as u128,
                };
                let known = match (&tag.enc, p.steps.is_empty()) {
                    (Enc::Single(v), _) => Some(*v),
                    (_, true) => match st.find(p.base + tag.off as u32, tag.size as u32) {
                        Some(Src::C(c)) => {
                            let mut b = vec![0u8; tag.off];
                            b.extend_from_slice(&c.to_le_bytes());
                            Some(unsafe { get_variant(b.as_ptr(), &tag) })
                        }
                        _ => match &tag.enc {
                            Enc::Niche { untagged, first, last, start }
                                if first == last
                                    && st.excludes(
                                        p.base + tag.off as u32,
                                        tag.size as u32,
                                        trunc(*start, tag.size),
                                    ) =>
                            {
                                Some(*untagged)
                            }
                            _ => None,
                        },
                    },
                    _ => None,
                };
                if let Some(v) = known {
                    return Some(bits(d, value(v), size as usize));
                }
                match &tag.enc {
                    // Discriminants 0, 1, 2…: reading it is enough.
                    Enc::Direct(t)
                        if t.iter().enumerate().all(|(i, x)| *x == i as u128 && value(i as u32) == *x)
                            && tag.size <= size =>
                    {
                        let u = |size| Num { kind: Kind::U, size };
                        Op::Conv { from: u(tag.size), to: u(size), d, a: Val::P(at(&p, tag.off)) }
                    }
                    _ => Op::Variant { d, p, tag, discr, size },
                }
            }
            Op::Switch { a: Val::C(x), t, cases, other } => {
                Op::Jump(cases.iter().find(|c| trunc(c.0, t.size) == trunc(x.get(), t.size)).map_or(other, |c| c.1))
            }
            Op::Switch { a: Val::P(p), t, cases, other } => {
                if cases.iter().all(|c| c.1 == other) {
                    return Some(Op::Jump(other));
                }
                let from = if p.steps.is_empty() { st.find(p.base, t.size as u32) } else { None };
                // Reading what gives the discriminant is enough.
                if let Some(Src::Niche { of, n, start, yes, no }) = from {
                    let to = |v| cases.iter().find(|c| trunc(c.0, t.size) == trunc(v, t.size)).map_or(other, |c| c.1);
                    return Some(Op::Switch {
                        a: Val::P(Lp { base: of, steps: [].into() }),
                        t: Num { kind: Kind::U, size: n },
                        cases: vec![(start, to(yes))].into(),
                        other: to(no),
                    });
                }
                // Cases already excluded by another test.
                let out = |c: u128| p.steps.is_empty() && st.excludes(p.base, t.size as u32, trunc(c, t.size));
                if cases.iter().any(|c| out(c.0)) {
                    let cases: Box<[_]> = cases.iter().filter(|c| !out(c.0)).copied().collect();
                    return Some(if cases.is_empty() {
                        Op::Jump(other)
                    } else {
                        Op::Switch { a: Val::P(p), t, cases, other }
                    });
                }
                if let Some(Src::Zext(s, n)) = from {
                    let cases = cases.iter().filter(|c| trunc(c.0, t.size) == trunc(c.0, n)).copied().collect();
                    return Some(Op::Switch {
                        a: Val::P(Lp { base: s, steps: [].into() }),
                        t: Num { kind: Kind::U, size: n },
                        cases,
                        other,
                    });
                }
                Op::Switch { a: Val::P(p), t, cases, other }
            }
            Op::Assert { a: Val::C(x), expected, .. } if (x.get() & 0xff != 0) == expected => return None,
            op => op,
        })
    }

    /// Updates what is known after the instruction.
    fn learn(&self, op: &mut Op<'db>, st: &mut Facts, tr: &Tracked) {
        // Copying a known address amounts to computing it again.
        if let Op::Copy { d, s: Val::P(s), n: 8 } = op
            && s.steps.is_empty()
            && let Some(Src::Addr(p)) = st.find(s.base, 8)
        {
            *op = Op::Addr { d: d.clone(), p, fat: false };
        }
        let limit = self.limit(op, st);
        let safe = matches!(&*op, Op::Checked { op, t, u, a, b, .. } if st.fits(*op, *t, *u, a, b));
        let mut moved = vec![];
        if let Op::Copy { d, s: Val::P(s), n } = &*op
            && d.steps.is_empty()
            && s.steps.is_empty()
            && self.is_tracked(tr, d.base)
        {
            // What is known about the pieces of the source holds for the copy.
            for f in &st.v {
                if f.at >= s.base && f.at + f.n <= s.base + *n as u32 && !matches!(f.src, Src::Slot(_)) {
                    moved.push(Fact { at: f.at - s.base + d.base, ..f.clone() });
                }
            }
        }
        each_access(op, |a| {
            if let A::Write(p, n) = a
                && p.steps.is_empty()
            {
                st.forget(p.base, n as u32);
            }
        });
        let clear = |s: u32, n: u32, d: u32, m: u32| s + n <= d || d + m <= s;
        match &*op {
            Op::Copy { d, s, n } if d.steps.is_empty() && self.is_tracked(tr, d.base) => {
                let n = *n as u32;
                match s {
                    Val::P(s) if s.steps.is_empty() && self.is_tracked(tr, s.base) && clear(s.base, n, d.base, n) => {
                        st.add(d.base, n, Src::Slot(s.base));
                    }
                    Val::C(c) if n <= 16 => st.add(d.base, n, Src::C(c.get())),
                    Val::M(p) => st.add(d.base, n, Src::M(*p)),
                    _ => {}
                }
                for f in moved {
                    if !uses(&f.src, |s, m| !clear(s, m, d.base, n)) {
                        st.v.push(f);
                    }
                }
            }
            Op::Addr { d, p, fat: false } if d.steps.is_empty() && self.is_tracked(tr, d.base) => {
                let simple = p.steps.is_empty()
                    || matches!(&*p.steps, [Step::Deref] | [Step::Deref, Step::Off(_)]) && self.is_tracked(tr, p.base);
                if simple && base_reads(p).all(|(s, m)| clear(s, m, d.base, 8)) {
                    st.add(d.base, 8, Src::Addr(p.clone()));
                }
            }
            Op::Conv { from, to, d, a: Val::P(s) }
                if from.kind == Kind::U
                    && to.kind == Kind::U
                    && d.steps.is_empty()
                    && s.steps.is_empty()
                    && self.is_tracked(tr, d.base)
                    && self.is_tracked(tr, s.base)
                    && clear(s.base, from.size as u32, d.base, to.size as u32) =>
            {
                st.add(d.base, to.size as u32, Src::Zext(s.base, from.size));
            }
            Op::Variant { d, p, tag, discr, size }
                if let Enc::Niche { untagged, first, last, start } = &tag.enc
                    && first == last
                    && tag.size <= 8
                    && d.steps.is_empty()
                    && p.steps.is_empty()
                    && self.is_tracked(tr, d.base)
                    && self.is_tracked(tr, p.base + tag.off as u32)
                    && clear(p.base + tag.off as u32, tag.size as u32, d.base, *size as u32) =>
            {
                let name = |v: u32| discr.as_ref().map_or(v as u128, |t| t[v as usize]);
                let (of, start) = (p.base + tag.off as u32, trunc(*start, tag.size));
                let src = Src::Niche { of, n: tag.size, start, yes: name(*first), no: name(*untagged) };
                st.add(d.base, *size as u32, src);
            }
            // Overflow known: once its test is gone, only an ordinary operation remains.
            Op::Checked { op, t, u, d, f, a, b } if t.kind != Kind::Fat => {
                let known = match (a, b) {
                    (Val::C(x), Val::C(y)) => Some(arith(*op, *t, trunc(x.get(), t.size), trunc(y.get(), u.size), *u)),
                    _ => None,
                };
                if let Some((r, _)) = known
                    && d.steps.is_empty()
                    && self.is_tracked(tr, d.base)
                {
                    st.add(d.base, t.size as u32, Src::C(trunc(r, t.size)));
                }
                let over = known.map(|k| k.1).or(safe.then_some(false));
                if let Some(o) = over
                    && f.steps.is_empty()
                    && self.is_tracked(tr, f.base)
                {
                    st.add(f.base, 1, Src::C(o as u128));
                }
            }
            _ => {}
        }
        self.bound(op, limit, st, tr);
    }

    /// Bytes alive at the entry of each block.
    pub fn liveness(&mut self, tr: &Tracked, ret: usize) -> Vec<Vec<u64>> {
        let (_, order) = self.preds();
        let mut live = vec![vec![0u64; tr.words]; self.blocks.len()];
        // Where each block goes.
        let mut next: Vec<Vec<u32>> = vec![vec![]; self.blocks.len()];
        for &b in &order {
            for op in &mut self.blocks[b as usize] {
                targets(op, |t, _| next[b as usize].push(*t));
            }
        }
        // When each block was last looked at, and when its set last changed: without news from the next ones, looking
        // again would give the same thing.
        let (mut seen, mut news, mut clock) = (vec![0u32; self.blocks.len()], vec![0u32; self.blocks.len()], 0);
        let mut l = vec![0u64; tr.words];
        loop {
            let mut changed = false;
            for &b in order.iter().rev() {
                let b = b as usize;
                if seen[b] != 0 && next[b].iter().all(|t| news[*t as usize] < seen[b]) {
                    continue;
                }
                clock += 1;
                seen[b] = clock;
                let mut ops = std::mem::take(&mut self.blocks[b]);
                l.fill(0);
                for op in ops.iter_mut().rev() {
                    self.back(op, &mut l, &live, tr, ret);
                }
                self.blocks[b] = ops;
                if live[b] != l {
                    live[b].copy_from_slice(&l);
                    clock += 1;
                    news[b] = clock;
                    changed = true;
                }
            }
            if !changed {
                return live;
            }
        }
    }
    /// Words and masks of the bytes of a register in the sets.
    fn bits(&self, tr: &Tracked, at: u32, n: u32, mut f: impl FnMut(usize, u64)) {
        let Some(i) = find_local(&self.locals, at) else { return };
        if tr.at[i] == NONE {
            return;
        }
        let (o, size) = self.locals[i];
        let (mut from, to) = (tr.at[i] + at - o, tr.at[i] + (at - o + n).min(size));
        while from < to {
            let (bit, end) = (from % 64, to.min((from / 64 + 1) * 64));
            f((from / 64) as usize, (!0 >> (64 - (end - from))) << bit);
            from = end;
        }
    }
    /// Takes the live set from after an instruction to before it.
    pub fn back(&self, op: &mut Op<'db>, l: &mut [u64], live: &[Vec<u64>], tr: &Tracked, ret: usize) {
        let join = |l: &mut [u64], t: u32| l.iter_mut().zip(&live[t as usize]).for_each(|(a, b)| *a |= b);
        let mut pads = false;
        targets(op, |t, u| if u { pads = true } else { join(l, *t) });
        if let Op::Return = op {
            self.bits(tr, 0, ret as u32, |i, m| l[i] |= m);
        }
        each_access(op, |a| {
            if let A::Write(p, n) = a
                && p.steps.is_empty()
            {
                self.bits(tr, p.base, n as u32, |i, m| l[i] &= !m);
            }
        });
        each_access(op, |a| {
            let mut read = |at: u32, n: u32| self.bits(tr, at, n, |i, m| l[i] |= m);
            if let Some(p) = lp_of(&a) {
                for (s, n) in base_reads(p) {
                    read(s, n);
                }
            }
            match &a {
                A::Read(Val::P(p), n) if p.steps.is_empty() => read(p.base, *n as u32),
                A::ReadAt(p, o, n) if p.steps.is_empty() => read(p.base + *o as u32, *n as u32),
                _ => {}
            }
        });
        // The unwind starts before the result is written.
        if pads {
            targets(op, |t, u| {
                if u {
                    join(l, *t);
                }
            });
        }
    }
    pub fn any_live(&self, tr: &Tracked, l: &[u64], at: u32, n: u32) -> bool {
        let mut r = false;
        self.bits(tr, at, n, |i, m| r |= l[i] & m != 0);
        r
    }

    /// Removes the writes that are never read, and writes directly to the destination what is computed only to be copied.
    fn backward(&mut self, ret: usize) -> bool {
        let tr = self.tracked();
        let live = self.liveness(&tr, ret);
        let mut changed = false;
        let mut l = vec![0u64; tr.words];
        for b in 0..self.blocks.len() {
            let mut ops = std::mem::take(&mut self.blocks[b]);
            // Copies of a register to another one, whose source is not read afterwards.
            let mut last = vec![];
            l.fill(0);
            let mut keep = vec![true; ops.len()];
            for i in (0..ops.len()).rev() {
                if let Op::Checked { op, t, u, d, f, a, b } = &ops[i]
                    && f.steps.is_empty()
                    && self.is_tracked(&tr, f.base)
                    && !self.any_live(&tr, &l, f.base, 1)
                {
                    ops[i] = Op::Bin { op: *op, t: *t, u: *u, d: d.clone(), a: a.clone(), b: b.clone() };
                    changed = true;
                }
                if ops[i].nature() == Nature::Pure {
                    let mut useless = true;
                    each_access(&mut ops[i], |a| {
                        if let A::Write(p, n) = a {
                            useless &= p.steps.is_empty()
                                && self.is_tracked(&tr, p.base)
                                && !self.any_live(&tr, &l, p.base, n as u32);
                        }
                    });
                    if useless {
                        keep[i] = false;
                        changed = true;
                        continue;
                    }
                }
                if let Op::Copy { d, s: Val::P(s), n } = &ops[i]
                    && d.steps.is_empty()
                    && s.steps.is_empty()
                    && self.is_tracked(&tr, d.base)
                    && self.is_tracked(&tr, s.base)
                    && !self.any_live(&tr, &l, s.base, *n as u32)
                    && (s.base + *n as u32 <= d.base || d.base + *n as u32 <= s.base)
                {
                    last.push(i);
                }
                self.back(&mut ops[i], &mut l, &live, &tr, ret);
            }
            for j in last.into_iter().rev() {
                let Op::Copy { d, s: Val::P(s), n } = &ops[j] else { unreachable!() };
                let (d, s, n) = (d.base, s.base, *n as u32);
                if let Some(i) = self.definition(&mut ops, &keep, j, s, d, n, &live, &tr) {
                    each_access(&mut ops[i], |a| {
                        if let A::Write(p, _) = a
                            && p.base == s
                            && p.steps.is_empty()
                        {
                            p.base = d;
                        }
                    });
                    keep[j] = false;
                    changed = true;
                }
            }
            let mut k = keep.iter();
            ops.retain(|_| *k.next().unwrap());
            self.blocks[b] = ops;
        }
        changed
    }
    /// Instruction of this block that computes `s`, if it can write to `d` instead.
    fn definition(
        &self,
        ops: &mut [Op<'db>],
        keep: &[bool],
        j: usize,
        s: u32,
        d: u32,
        n: u32,
        live: &[Vec<u64>],
        tr: &Tracked,
    ) -> Option<usize> {
        let hits = |at: u32, m: u32, x: u32| at < x + n && x < at + m;
        for i in (0..j).rev().filter(|i| keep[*i]) {
            let mut pad = false;
            targets(&mut ops[i], |t, u| {
                pad |=
                    u && (self.any_live(tr, &live[*t as usize], d, n) || self.any_live(tr, &live[*t as usize], s, n));
            });
            if pad {
                return None;
            }
            let careful = ops[i].writes_early();
            let (mut found, mut blocked) = (false, false);
            for a in accesses(&mut ops[i]) {
                if let Some(p) = lp_of(&a) {
                    for (x, m) in base_reads(p) {
                        blocked |= hits(x, m, s) || hits(x, m, d) && careful;
                        found |= hits(x, m, d);
                    }
                }
                match &a {
                    A::Write(p, m) if p.steps.is_empty() => {
                        if p.base == s && *m as u32 == n {
                            found = true;
                        } else {
                            blocked |= hits(p.base, *m as u32, s) || hits(p.base, *m as u32, d);
                        }
                    }
                    A::Read(Val::P(p), m) if p.steps.is_empty() => {
                        blocked |= hits(p.base, *m as u32, s) || careful && hits(p.base, *m as u32, d);
                        found |= hits(p.base, *m as u32, d);
                    }
                    A::ReadAt(p, o, m) if p.steps.is_empty() => {
                        blocked |= hits(p.base + *o as u32, *m as u32, s);
                        found |= hits(p.base + *o as u32, *m as u32, d);
                    }
                    _ => {}
                }
            }
            if blocked {
                return None;
            }
            if found {
                // Either it is the definition of `s`, or only a read of `d`, which forbids going any higher.
                let writes = accesses(&mut ops[i])
                    .iter()
                    .any(|a| matches!(a, A::Write(p, m) if p.steps.is_empty() && p.base == s && *m as u32 == n));
                return writes.then_some(i);
            }
        }
        None
    }

    /// Repeats the passes until nothing changes. `budget`: instructions that `split_joins` can still copy.
    fn settle(&mut self, ret: usize, mut budget: Option<&mut usize>) {
        for round in 0..32 {
            // Each copy can unroll one more turn of a small loop, and calls for another look at the whole function.
            if round == MAX_COPIES {
                budget = None;
            }
            let a = self.forward();
            self.cfg();
            let b = self.backward(ret);
            let c = budget.as_deref_mut().is_some_and(|n| self.split_joins(n));
            self.cfg();
            if !a && !b && !c {
                break;
            }
        }
    }
    pub fn optimize(&mut self, ret: usize) {
        self.cfg();
        // Inlining leaves dead blocks, that each pass would go through.
        self.compact();
        let mut budget = 200 + self.size() / 2;
        self.settle(ret, Some(&mut budget));
        if self.detach(ret) {
            self.settle(ret, None);
        }
        if self.loops(ret) {
            self.cfg();
            self.settle(ret, None);
        }
        self.compact();
        self.weight = self.size();
    }

    /// Removes the dead blocks, so that the size reflects the real code.
    fn compact(&mut self) {
        let (_, mut order) = self.preds();
        order.sort();
        let mut to = vec![NONE; self.blocks.len()];
        for (i, b) in order.iter().enumerate() {
            to[*b as usize] = i as u32;
        }
        let mut old = std::mem::take(&mut self.blocks);
        self.blocks = order.iter().map(|b| std::mem::take(&mut old[*b as usize])).collect();
        for b in &mut self.blocks {
            for op in b {
                targets(op, |t, _| *t = to[*t as usize]);
            }
        }
        for r in &mut self.roots {
            r.1 = to[r.1 as usize];
        }
    }

    /// Chooses the specialized operations and puts the blocks end to end.
    pub fn emit(mut self, old: &Code<'db>) -> Code<'db> {
        let kept = self.clone();
        let scratch = self.frame.next_multiple_of(16) as u32;
        self.frame = scratch as usize + 48;
        let tr = self.tracked();
        let live = self.liveness(&tr, old.ret);
        let (_, order) = self.preds();
        let mut starts = vec![NONE; self.blocks.len()];
        let mut placed = vec![];
        // Execution starts at the first instruction: the entry block goes first.
        for b in std::iter::once(0).chain(order) {
            let mut b = b;
            while starts[b as usize] == NONE {
                starts[b as usize] = 0;
                placed.push(b);
                match self.blocks[b as usize].last() {
                    Some(Op::Jump(t)) => b = *t,
                    _ => break,
                }
            }
        }
        // Every loop goes through a jump to a block already visited: that is where the turns are counted.
        let (_, order) = self.preds();
        let mut rank = vec![0; self.blocks.len()];
        for (i, b) in order.iter().enumerate() {
            rank[*b as usize] = i;
        }
        let mut heads = vec![false; self.blocks.len()];
        for b in &order {
            let r = rank[*b as usize];
            for op in &mut self.blocks[*b as usize] {
                targets(op, |t, _| heads[*t as usize] |= rank[*t as usize] <= r);
            }
        }
        let mut ops: Vec<Op<'db>> = vec![];
        for (i, b) in placed.iter().enumerate() {
            starts[*b as usize] = ops.len() as u32;
            if heads[*b as usize] {
                ops.push(Op::Tick(*b));
            }
            let mut src = std::mem::take(&mut self.blocks[*b as usize]);
            let mut dead_after = vec![false; src.len()];
            // The condition of a jump is often a boolean used only by it.
            let mut l = vec![0u64; tr.words];
            for i in (0..src.len()).rev() {
                if let Op::Switch { a: Val::P(p), .. } | Op::Assert { a: Val::P(p), .. } = &src[i]
                    && p.steps.is_empty()
                    && self.is_tracked(&tr, p.base)
                {
                    let mut out = l.clone();
                    targets(&mut src[i], |t, _| out.iter_mut().zip(&live[*t as usize]).for_each(|(a, b)| *a |= b));
                    let (Op::Switch { a: Val::P(p), .. } | Op::Assert { a: Val::P(p), .. }) = &src[i] else {
                        unreachable!()
                    };
                    dead_after[i] = !self.any_live(&tr, &out, p.base, 1);
                }
                self.back(&mut src[i], &mut l, &live, &tr, old.ret);
            }
            let next = placed.get(i + 1);
            let mut it = src.into_iter().zip(dead_after).peekable();
            while let Some((op, _)) = it.next() {
                if let Op::Jump(t) = &op
                    && next == Some(t)
                {
                    continue;
                }
                let fused = match it.peek() {
                    Some((n, true)) => fast::fuse(&op, n, scratch, &mut ops),
                    _ => false,
                };
                if fused {
                    it.next();
                } else {
                    fast::select(op, scratch, &mut ops);
                }
            }
        }
        for op in &mut ops {
            targets(op, |t, _| *t = starts[*t as usize]);
        }
        let osr = self.roots.iter().map(|(pc, b)| (*pc, starts[*b as usize])).collect();
        Code {
            ops,
            frame: self.frame.next_multiple_of(16),
            align: old.align,
            args: old.args.clone(),
            ret: old.ret,
            name: old.name.clone(),
            osr,
            inlined: self.inlined,
            opt: Some(Box::new(kept)),
            ..Default::default()
        }
    }
}

pub struct Tracked {
    at: Vec<u32>,
    pub words: usize,
}

#[derive(Clone, Debug, PartialEq)]
enum Src {
    Slot(u32),
    C(u128),
    M(*const u8),
    Addr(Lp),
    Zext(u32, u8),
    /// Unsigned integer less than this.
    Below(u128),
    /// Integer different from this.
    Not(u128),
    /// Discriminant of an `Option<&T>` or the like: `yes` if the `n` bytes at `of` are `start`, otherwise `no`.
    Niche {
        of: u32,
        n: u8,
        start: u128,
        yes: u128,
        no: u128,
    },
    /// Boolean: are the `n` bytes at `of` less than `k`? Its opposite if `yes` is false.
    Test {
        of: u32,
        n: u32,
        k: u128,
        yes: bool,
    },
}
#[derive(Clone, Debug, PartialEq)]
struct Fact {
    at: u32,
    n: u32,
    src: Src,
}
struct Facts {
    v: Vec<Fact>,
    /// Largest limit worth remembering: beyond, no comparison of the function would use it.
    top: u128,
}

/// Is this true of some bytes of the frame on which this origin depends?
fn uses(s: &Src, mut f: impl FnMut(u32, u32) -> bool) -> bool {
    match s {
        Src::Addr(p) => base_reads(p).any(|(s, n)| f(s, n)),
        Src::Zext(s, n) | Src::Niche { of: s, n, .. } => f(*s, *n as u32),
        Src::Test { of, n, .. } => f(*of, *n),
        _ => false,
    }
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
    /// Origin of these bytes, preferably a constant or an address.
    fn find(&self, at: u32, n: u32) -> Option<Src> {
        let mut best = None;
        for f in self.v.iter().rev().filter(|f| f.at <= at && at + n <= f.at + f.n) {
            match Self::part(f, at, n) {
                Some(Src::Slot(s)) => best = best.or(Some(Src::Slot(s))),
                None | Some(Src::Below(_) | Src::Not(_) | Src::Test { .. }) => {}
                s => return s,
            }
        }
        best
    }
    fn add(&mut self, at: u32, n: u32, src: Src) {
        if self.v.len() >= 96 {
            self.v.remove(0);
        }
        let f = Fact { at, n, src };
        if !self.v.contains(&f) {
            self.v.push(f);
        }
    }
    /// These bytes have just changed.
    fn forget(&mut self, at: u32, n: u32) {
        if n == 0 {
            return;
        }
        let mut more = vec![];
        self.v.retain(|f| {
            let cut = |s: u32, m: u32| at < s + m && s < at + n;
            // Holes, relative to the start of the fact, to be removed.
            let mut holes = vec![];
            if cut(f.at, f.n) {
                holes.push((at.max(f.at) - f.at, (at + n).min(f.at + f.n) - f.at));
            }
            if let Src::Slot(s) = f.src
                && cut(s, f.n)
            {
                holes.push((at.max(s) - s, (at + n).min(s + f.n) - s));
            }
            if uses(&f.src, cut) {
                return false;
            }
            if holes.is_empty() {
                return true;
            }
            holes.sort();
            let mut from = 0;
            for (a, b) in holes.into_iter().chain([(f.n, f.n)]) {
                if a > from
                    && let Some(src) = Self::part(f, f.at + from, a - from)
                {
                    more.push(Fact { at: f.at + from, n: a - from, src });
                }
                from = from.max(b);
            }
            false
        });
        self.v.extend(more);
    }
}

/// Result of an operation on integers that a constant operand makes trivial.
fn simpler(op: Bin, t: Num, u: Num, a: &Val, b: &Val) -> Option<Val> {
    use Bin::*;
    let known = |v: &Val, n: u8| if let Val::C(c) = v { Some(trunc(c.get(), n)) } else { None };
    let (x, y) = (known(a, t.size), known(b, u.size));
    match (op, x, y) {
        (Add | Sub | Or | Xor | Shl | Shr, _, Some(0)) | (Mul | Div, _, Some(1)) => Some(a.clone()),
        (Add | Or | Xor, Some(0), _) | (Mul, Some(1), _) => Some(b.clone()),
        (And | Mul, Some(0), _) | (And | Mul, _, Some(0)) => Some(Val::c(0)),
        (Lt, _, Some(0)) | (Gt, Some(0), _) if t.kind == Kind::U => Some(Val::c(0)),
        (Ge, _, Some(0)) | (Le, Some(0), _) if t.kind == Kind::U => Some(Val::c(1)),
        _ => None,
    }
}
/// Does this constant exclude any overflow, whatever the first operand is?
fn fits(op: Bin, t: Num, u: Num, b: &Val) -> bool {
    let Val::C(c) = b else { return false };
    let y = trunc(c.get(), u.size);
    match op {
        Bin::Add | Bin::Sub => y == 0,
        Bin::Mul => y <= 1,
        Bin::Shl | Bin::Shr => y < t.size as u128 * 8,
        _ => false,
    }
}

pub fn at(d: &Lp, o: usize) -> Lp {
    let mut d = d.clone();
    if d.steps.is_empty() {
        d.base += o as u32;
    } else if o != 0 {
        let mut s = d.steps.to_vec();
        if let Some(Step::Off(p)) = s.last_mut() {
            *p = p.wrapping_add(o);
        } else {
            s.push(Step::Off(o));
        }
        d.steps = s.into();
    }
    d
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reg(base: u32) -> Lp {
        Lp { base, steps: [].into() }
    }
    fn copy(d: u32, s: u32) -> Op<'static> {
        Op::Copy { d: reg(d), s: Val::P(reg(s)), n: 8 }
    }
    fn add(d: u32, a: u32, b: u32) -> Op<'static> {
        let t = Num { kind: Kind::U, size: 8 };
        Op::Bin { op: Bin::Add, t, u: t, d: reg(d), a: Val::P(reg(a)), b: Val::P(reg(b)) }
    }
    /// Eight-byte registers, one every eight bytes.
    fn ir(blocks: Vec<Vec<Op<'static>>>) -> Ir<'static> {
        Ir {
            blocks,
            locals: (0..8).map(|i| (i * 8, 8)).collect(),
            frame: 64,
            roots: vec![],
            inlined: vec![],
            weight: 0,
        }
    }
    fn seen(ops: &[Op<'_>]) -> Vec<(u32, Vec<u32>)> {
        ops.iter()
            .filter_map(|op| {
                let (mut d, mut s) = (None, vec![]);
                for a in accesses(&mut op.clone()) {
                    match a {
                        A::Write(p, _) => d = Some(p.base),
                        A::Read(Val::P(p), _) => s.push(p.base),
                        _ => {}
                    }
                }
                Some((d?, s))
            })
            .collect()
    }

    #[test]
    fn part_of_a_fact() {
        let mut f = Facts { v: vec![], top: 0 };
        f.add(8, 8, Src::C(0x8877_6655_4433_2211));
        assert_eq!(
            (f.find(8, 8), f.find(10, 2), f.find(15, 1)),
            (Some(Src::C(0x8877_6655_4433_2211)), Some(Src::C(0x4433)), Some(Src::C(0x88)))
        );
        assert_eq!((f.find(7, 2), f.find(15, 2)), (None, None));
        f.add(16, 8, Src::Slot(40));
        assert_eq!(f.find(20, 4), Some(Src::Slot(44)));
        // An address is only known whole.
        f.add(24, 8, Src::Addr(reg(48)));
        assert_eq!((f.find(24, 8), f.find(24, 4)), (Some(Src::Addr(reg(48))), None));
        // A constant is better than another register, whichever comes last.
        f.add(16, 8, Src::C(5));
        f.add(16, 8, Src::Slot(56));
        assert_eq!(f.find(16, 8), Some(Src::C(5)));
    }
    #[test]
    fn forgotten_bytes() {
        let known = |src: Src, at: u32, n: u32| {
            let mut f = Facts { v: vec![], top: 0 };
            f.add(8, 8, src);
            f.forget(at, n);
            f
        };
        // The middle changes: both ends remain.
        let f = known(Src::C(0x8877_6655_4433_2211), 10, 2);
        assert_eq!(
            (f.find(8, 2), f.find(12, 4), f.find(8, 8), f.find(10, 1), f.find(11, 2)),
            (Some(Src::C(0x2211)), Some(Src::C(0x8877_6655)), None, None, None)
        );
        // Same thing if the copied register changes, or both of them.
        let f = known(Src::Slot(32), 32, 4);
        assert_eq!((f.find(8, 4), f.find(12, 4)), (None, Some(Src::Slot(36))));
        let mut f = known(Src::Slot(32), 33, 1);
        f.forget(14, 2);
        assert_eq!(
            (f.find(8, 1), f.find(9, 1), f.find(10, 4), f.find(14, 1)),
            (Some(Src::Slot(32)), None, Some(Src::Slot(34)), None)
        );
        // What depends on a changed register to compute an address is entirely lost.
        let through = Lp { base: 32, steps: [Step::Deref].into() };
        assert!(known(Src::Addr(through.clone()), 39, 1).v.is_empty());
        assert_eq!(known(Src::Addr(through), 40, 8).v.len(), 1);
        // Neighbors, and nothing at all.
        for (at, n) in [(0, 8), (16, 8), (12, 0)] {
            assert_eq!(known(Src::C(1), at, n).find(8, 8), Some(Src::C(1)), "{at} {n}");
        }
    }
    #[test]
    fn a_copy_gives_way_to_its_computation() {
        // `s` (16) is only computed to be copied to the result.
        let run = |ops: Vec<Op<'static>>| {
            let mut i = ir(vec![ops]);
            i.backward(8);
            seen(&i.blocks[0])
        };
        assert_eq!(run(vec![add(16, 8, 24), copy(0, 16), Op::Return]), [(0, vec![8, 24])]);
        // It is read again afterwards: the copy stays.
        assert_eq!(run(vec![add(16, 8, 24), copy(0, 16), add(0, 0, 16), Op::Return]).len(), 3);
        // The destination is read in between: writing it earlier would change that read.
        assert_eq!(
            run(vec![copy(0, 8), add(16, 8, 24), add(32, 0, 0), copy(0, 16), add(0, 0, 32), Op::Return])[1..3],
            [(16, vec![8, 24]), (32, vec![0, 0])]
        );
        // The computation itself can read the destination: it reads before it writes.
        assert_eq!(run(vec![copy(0, 8), add(16, 0, 0), copy(0, 16), Op::Return]).last(), Some(&(0, vec![0, 0])));
        // `Repeat` writes before it has read everything.
        let fill = Op::Repeat { d: reg(16), s: Val::P(reg(0)), n: 4, count: 2 };
        assert_eq!(run(vec![copy(0, 8), fill, copy(0, 16), Op::Return]).len(), 3);
    }
    #[test]
    fn blocks_are_renumbered() {
        // Block 1 is no longer reached; 3 is where the interpreter can enter.
        let t = Num { kind: Kind::U, size: 8 };
        let branch = Op::Switch { a: Val::P(reg(8)), t, cases: [(1, 4)].into(), other: 2 };
        let mut i = ir(vec![
            vec![branch],
            vec![Op::Resume],
            vec![copy(0, 8), Op::Return],
            vec![Op::Jump(2)],
            vec![Op::Raise { a: Val::P(reg(0)), unwind: 3 }],
        ]);
        i.roots = vec![(77, 3)];
        i.compact();
        assert_eq!(i.blocks.len(), 4);
        let ends: Vec<Vec<u32>> = i
            .blocks
            .iter_mut()
            .map(|b| {
                let mut v = vec![];
                targets(b.last_mut().unwrap(), |t, _| v.push(*t));
                v
            })
            .collect();
        assert_eq!((ends, i.roots), (vec![vec![3, 1], vec![], vec![1], vec![2]], vec![(77, 2)]));
    }

    #[test]
    fn trivial_operations() {
        let t = |kind, size| Num { kind, size };
        let (x, c) = (Val::P(reg(8)), |c: i128| Val::c(c as u128));
        let go =
            |op, t, a: &Val, b: &Val| simpler(op, t, t, a, b).map(|v| if let Val::C(c) = v { c.get() } else { 99 });
        for t in [t(Kind::U, 4), t(Kind::I, 4)] {
            assert_eq!(go(Bin::Mul, t, &x, &c(1)), Some(99));
            assert_eq!(go(Bin::Sub, t, &x, &c(0)), Some(99));
            assert_eq!(go(Bin::Sub, t, &c(0), &x), None);
            assert_eq!(go(Bin::Shl, t, &c(0), &x), None);
            assert_eq!(go(Bin::And, t, &c(0), &x), Some(0));
            // Only the bytes of the type count.
            assert_eq!(go(Bin::Add, t, &x, &c(1 << 32)), Some(99));
        }
        assert_eq!(go(Bin::Lt, t(Kind::U, 4), &x, &c(0)), Some(0));
        assert_eq!(go(Bin::Lt, t(Kind::I, 4), &x, &c(0)), None);
        assert!(
            fits(Bin::Shl, t(Kind::U, 4), t(Kind::U, 4), &c(31))
                && !fits(Bin::Shl, t(Kind::U, 4), t(Kind::U, 4), &c(32))
        );
        assert!(
            !fits(Bin::Shr, t(Kind::U, 4), t(Kind::I, 4), &c(-1))
                && !fits(Bin::Mul, t(Kind::I, 1), t(Kind::I, 1), &c(-1))
        );
    }
    /// The test of an overflow between constants disappears, and with it all the computation.
    #[test]
    fn known_overflow() {
        let t = Num { kind: Kind::U, size: 8 };
        let go = |x: u128| {
            let mut ir = ir(vec![
                vec![
                    Op::Checked { op: Bin::Mul, t, u: t, d: reg(8), f: reg(16), a: Val::c(x), b: Val::c(2) },
                    Op::Assert { a: Val::P(reg(16)), expected: false, fail: 1 },
                    Op::Copy { d: reg(0), s: Val::P(reg(8)), n: 8 },
                    Op::Return,
                ],
                vec![Op::Unreachable],
            ]);
            ir.optimize(8);
            ir.blocks.remove(0)
        };
        let done = go(8);
        assert!(matches!(&done[..], [Op::Copy { s: Val::C(c), .. }, Op::Return] if c.get() == 16), "{done:?}");
        assert!(go(1 << 63).iter().any(|o| matches!(o, Op::Assert { .. })));
    }
    const U64: Num = Num { kind: Kind::U, size: 8 };
    fn test(at: u32, cases: Vec<(u128, u32)>, other: u32) -> Op<'static> {
        Op::Switch { a: Val::P(reg(at)), t: U64, cases: cases.into(), other }
    }
    /// The second test of the same value is already settled on each side.
    #[test]
    fn each_side_of_a_test_knows() {
        let mut g = ir(vec![
            vec![test(8, vec![(7, 1)], 2)],
            vec![test(8, vec![(7, 3)], 4)],
            vec![test(8, vec![(7, 3), (9, 4)], 5)],
            vec![add(0, 16, 16), Op::Return],
            vec![add(0, 24, 24), Op::Return],
            vec![add(0, 32, 32), Op::Return],
        ]);
        g.forward();
        assert!(matches!(g.blocks[1][..], [Op::Jump(3)]), "{:?}", g.blocks[1]);
        // Only the case that is still possible remains.
        let Op::Switch { cases, other: 5, .. } = &g.blocks[2][0] else { panic!("{:?}", g.blocks[2]) };
        assert_eq!(cases[..], [(9, 4)]);
    }
    /// The test of an `Option<&T>` reads the pointer, whatever the numbers of the variants are.
    #[test]
    fn option_of_a_reference() {
        for (none, some) in [(0, 1), (5, 3)] {
            let enc = Enc::Niche { untagged: 1, first: 0, last: 0, start: 0 };
            let tag = Box::new(Tag { off: 0, size: 8, enc });
            let discr: Option<Box<[u128]>> = Some([none, some].into());
            let mut g = ir(vec![
                vec![
                    Op::Variant { d: reg(16), p: reg(8), tag, discr, size: 8 },
                    test(16, vec![(some, 1), (none, 2)], 3),
                ],
                vec![add(0, 8, 8), Op::Return],
                vec![add(0, 24, 24), Op::Return],
                vec![Op::Unreachable],
            ]);
            g.settle(8, None);
            let [Op::Switch { a: Val::P(p), cases, other, .. }] = &g.blocks[0][..] else { panic!("{:?}", g.blocks[0]) };
            assert_eq!((p.base, &cases[..], *other), (8, &[(0, 2)][..], 1));
        }
    }
}
