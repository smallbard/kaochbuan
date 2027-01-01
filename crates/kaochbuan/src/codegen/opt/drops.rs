//! A variable whose address only goes to its `drop` does not have to stay in memory until then.
use super::{A, Ir, accesses, targets};
use crate::codegen::bytecode::*;

/// Beyond this size, the copy costs more than what the registers bring.
const MAX_COPY: u32 = 64;
/// Instructions of a short loop.
const SHORT: usize = 60;

impl Ir<'_> {
    /// Variables modified in a short loop: elsewhere, registers bring less than what analyzing the function again costs.
    fn in_loops(&mut self) -> Vec<bool> {
        let (_, order) = self.preds();
        let mut rank = vec![usize::MAX; self.blocks.len()];
        order.iter().enumerate().for_each(|(i, b)| rank[*b as usize] = i);
        let sizes: Vec<usize> = order.iter().map(|b| self.blocks[*b as usize].len()).collect();
        // Blocks between the target of a jump backward and this jump.
        let mut inside = vec![false; order.len()];
        for (i, b) in order.iter().enumerate() {
            for op in &mut self.blocks[*b as usize] {
                targets(op, |t, _| {
                    let from = rank[*t as usize];
                    if from <= i && sizes[from..=i].iter().sum::<usize>() <= SHORT {
                        inside[from..=i].fill(true);
                    }
                });
            }
        }
        let mut used = vec![];
        for (_, b) in order.iter().enumerate().filter(|(i, _)| inside[*i]) {
            for op in self.blocks[*b as usize].iter_mut().filter(|op| !matches!(op, Op::DropAt { .. })) {
                used.extend(accesses(op).iter().filter_map(|a| match a {
                    A::Write(p, _) if p.steps.is_empty() => Some(p.base),
                    _ => None,
                }));
            }
        }
        let mut out = vec![false; self.locals.len()];
        used.into_iter().filter_map(|at| self.local(at)).for_each(|(i, _)| out[i] = true);
        out
    }
    /// Drops copies of these variables: nothing else knows their address, so they can live in registers. True if
    /// something changed.
    pub(super) fn detach(&mut self, ret: usize) -> bool {
        let mut drops = vec![];
        for (b, ops) in self.blocks.iter().enumerate() {
            if let Some(Op::DropAt { p, .. }) = ops.last()
                && p.steps.is_empty()
                && let Some((i, _)) = self.local(p.base)
                && self.locals[i].1 <= MAX_COPY
            {
                drops.push((b, i));
            }
        }
        if drops.is_empty() {
            return false;
        }
        let used = self.in_loops();
        drops.retain(|d| used[d.1]);
        if drops.is_empty() {
            return false;
        }
        // If it goes elsewhere too, the variable stays where it is.
        let tr = self.tracked_but(true);
        // A place can be read after its `drop`, by unsafe code: the copy would hide what `drop` wrote.
        let live = self.liveness(&tr, ret);
        let mut stay = vec![false; self.locals.len()];
        for (b, i) in &drops {
            let (at, n) = self.locals[*i];
            let mut after = vec![];
            targets(self.blocks[*b].last_mut().expect("a drop"), |t, _| after.push(*t as usize));
            stay[*i] |= !self.is_tracked(&tr, at) || after.iter().any(|t| self.any_live(&tr, &live[*t], at, n));
        }
        let mut copies = vec![None; self.locals.len()];
        let mut changed = false;
        for (b, i) in drops {
            if stay[i] {
                continue;
            }
            let (at, n) = self.locals[i];
            let to = *copies[i].get_or_insert_with(|| {
                // Same alignment.
                let to = (self.frame.next_multiple_of(64) + at as usize % 64) as u32;
                self.locals.push((to, n));
                self.frame = (to + n) as usize;
                to
            });
            let ops = &mut self.blocks[b];
            let Some(Op::DropAt { p, .. }) = ops.last_mut() else { unreachable!() };
            p.base = p.base - at + to;
            let place = |base| Lp { base, steps: [].into() };
            ops.insert(ops.len() - 1, Op::Copy { d: place(to), s: Val::P(place(at)), n: n as usize });
            changed = true;
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{codegen::values::*, il::Bin};

    /// A loop that modifies @0, which the last block drops; `after`: what follows.
    fn run(mut inside: Vec<Op<'static>>, after: Vec<Op<'static>>) -> (bool, Ir<'static>) {
        let reg = |base| Lp { base, steps: [].into() };
        let u = |size| Num { kind: Kind::U, size };
        let val = |base| Val::P(reg(base));
        inside.push(Op::Bin { op: Bin::Add, t: u(8), u: u(8), d: reg(8), a: val(8), b: val(16) });
        inside.push(Op::Switch { a: val(16), t: u(8), cases: vec![(0, 1)].into(), other: 2 });
        let blocks =
            vec![vec![Op::Jump(1)], inside, vec![Op::DropAt { e: None, p: reg(8), next: 3, unwind: NONE }], after];
        let locals = vec![(0, 8), (8, 8), (16, 8), (24, 8)];
        let mut ir = Ir { blocks, locals, frame: 32, roots: vec![], inlined: vec![], weight: 0 };
        (ir.detach(8), ir)
    }
    #[test]
    fn only_what_nobody_can_see() {
        let reg = |base| Lp { base, steps: [].into() };
        let (done, mut ir) = run(vec![], vec![Op::Return]);
        let [Op::Copy { d, s: Val::P(s), n: 8 }, Op::DropAt { p, .. }] = &ir.blocks[2][..] else {
            panic!("{:?}", ir.blocks[2])
        };
        assert!(done && s.base == 8 && d.base == p.base && p.base >= 32 && ir.frame >= p.base as usize + 8);
        assert_eq!(p.base % 64, 8);
        let tr = ir.tracked();
        assert!(ir.is_tracked(&tr, 8));
        // Read after its `drop`.
        let read = Op::Copy { d: reg(0), s: Val::P(reg(8)), n: 8 };
        assert!(!run(vec![], vec![read, Op::Return]).0);
        // Its address also goes elsewhere.
        assert!(!run(vec![Op::Addr { d: reg(24), p: reg(8), fat: false }], vec![Op::Return]).0);
    }
}
