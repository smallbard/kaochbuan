//! Loops of a single block, the innermost ones: what does not change from one turn to the next is done once, before.
use super::{A, Ir, MAX_FRAME, Tracked, accesses, base_reads, lp_of, targets, via_pointer};
use crate::codegen::bytecode::*;

fn hits(a: (u32, u32), b: (u32, u32)) -> bool {
    a.0 < b.0 + b.1 && b.0 < a.0 + a.1
}
/// Registers written, whole or not.
fn written(op: &mut Op<'_>) -> Vec<(u32, u32)> {
    accesses(op)
        .iter()
        .filter_map(|a| match a {
            A::Write(p, n) if p.steps.is_empty() => Some((p.base, *n as u32)),
            _ => None,
        })
        .collect()
}
/// Simple computation, which only touches the places it names.
fn plain(op: &Op<'_>) -> bool {
    matches!(op, Op::Copy { .. } | Op::Bin { .. } | Op::Checked { .. } | Op::Un { .. } | Op::Conv { .. })
}

impl<'db> Ir<'db> {
    /// True if something moved.
    pub(super) fn loops(&mut self, ret: usize) -> bool {
        let mut found = vec![];
        for (b, ops) in self.blocks.iter_mut().enumerate().skip(1) {
            if let Some(op @ Op::Switch { .. }) = ops.last_mut() {
                targets(op, |t, _| {
                    if *t as usize == b {
                        found.push(b);
                    }
                });
            }
        }
        found.dedup();
        if found.is_empty() {
            return false;
        }
        let tr = self.tracked();
        let live = self.liveness(&tr, ret);
        let mut escaped = None;
        let mut changed = false;
        for b in found {
            let mut ops = std::mem::take(&mut self.blocks[b]);
            let mut before = self.hoist(&mut ops, b, &live, &tr);
            let mut after = vec![];
            if ops[..ops.len() - 1].iter().all(plain) {
                let escaped = escaped.get_or_insert_with(|| self.escaped());
                self.promote(&mut ops, &mut before, &mut after, escaped);
            }
            if before.is_empty() {
                self.blocks[b] = ops;
                continue;
            }
            changed = true;
            // Whoever entered the loop first goes through the new block.
            let door = self.blocks.len() as u32;
            for op in self.blocks.iter_mut().flatten() {
                targets(op, |t, _| {
                    if *t as usize == b {
                        *t = door;
                    }
                });
            }
            for r in &mut self.roots {
                if r.1 as usize == b {
                    r.1 = door;
                }
            }
            before.push(Op::Jump(b as u32));
            self.blocks.push(before);
            if !after.is_empty() {
                let mut exits = vec![];
                let first = self.blocks.len() as u32;
                targets(ops.last_mut().unwrap(), |t, _| {
                    if *t as usize != b {
                        exits.push(*t);
                        *t = first + exits.len() as u32 - 1;
                    }
                });
                for t in exits {
                    let mut out = after.clone();
                    out.push(Op::Jump(t));
                    self.blocks.push(out);
                }
            }
            self.blocks[b] = ops;
        }
        changed
    }

    /// Takes out of the loop the computations and the tests whose operands do not change.
    fn hoist(&self, ops: &mut Vec<Op<'db>>, b: usize, live: &[Vec<u64>], tr: &Tracked) -> Vec<Op<'db>> {
        let own = |p: &Lp| p.steps.is_empty() && self.is_tracked(tr, p.base);
        let mut writes: Vec<Vec<(u32, u32)>> = ops.iter_mut().map(written).collect();
        let mut out = vec![];
        let mut stay = vec![];
        // Registers written by what stays; `quiet`: nothing else can be noticed, neither a write nor a panic.
        let (mut wrote, mut quiet): (Vec<(u32, u32)>, bool) = (vec![], true);
        for (i, mut op) in std::mem::take(ops).into_iter().enumerate() {
            let candidate = plain(&op) || matches!(op, Op::Assert { .. });
            let fixed = candidate
                && accesses(&mut op).iter().all(|a| match a {
                    A::Read(Val::P(p), n) => own(p) && !writes.iter().flatten().any(|w| hits(*w, (p.base, *n as u32))),
                    A::Read(..) => true,
                    A::Write(p, n) => {
                        let n = *n as u32;
                        // Alive at the entry: read before this, by the loop or after a panic.
                        own(p)
                            && writes.iter().flatten().filter(|w| hits(**w, (p.base, n))).count() == 1
                            && !self.any_live(tr, &live[b], p.base, n)
                    }
                    _ => false,
                })
                && match &op {
                    // A panic must find what happened before it, and nothing more.
                    Op::Assert { fail, .. } => {
                        quiet && !wrote.iter().any(|(at, n)| self.any_live(tr, &live[*fail as usize], *at, *n))
                    }
                    _ => true,
                };
            if fixed {
                writes[i].clear();
                out.push(op);
                continue;
            }
            quiet &= plain(&op) && accesses(&mut op).iter().all(|a| !matches!(a, A::Write(p, _) if !own(p)));
            wrote.extend(&writes[i]);
            stay.push(op);
        }
        *ops = stay;
        out
    }

    /// Variables whose address is taken: a pointer can lead to them.
    fn escaped(&mut self) -> Vec<bool> {
        let mut found = vec![];
        for op in self.blocks.iter_mut().flatten() {
            for a in accesses(op) {
                if let A::Escape(p) = a
                    && !via_pointer(p)
                {
                    found.push(p.base);
                }
            }
        }
        let mut out = vec![false; self.locals.len()];
        for at in found {
            match self.local(at) {
                Some((i, _)) => out[i] = true,
                // Unknown: nothing is safe.
                None => return vec![true; self.locals.len()],
            }
        }
        out
    }

    /// Keeps in a register the elements of the local arrays always found at the same place, such as `r[i][j]` in a loop
    /// on `k`. The loop only contains simple computations: it cannot be left halfway.
    fn promote(
        &mut self,
        ops: &mut [Op<'db>],
        before: &mut Vec<Op<'db>>,
        after: &mut Vec<Op<'db>>,
        escaped: &mut Vec<bool>,
    ) {
        let mut places: Vec<(Lp, usize, bool)> = vec![];
        let mut writes = vec![];
        for op in ops.iter_mut() {
            writes.extend(written(op));
            for a in accesses(op) {
                let (n, write) = match &a {
                    A::Read(_, n) => (*n, false),
                    A::Write(_, n) => (*n, true),
                    _ => return,
                };
                let Some(p) = lp_of(&a).filter(|_| n > 0) else { continue };
                match places.iter_mut().find(|q| q.0 == *p && q.1 == n) {
                    Some(q) => q.2 |= write,
                    None => places.push((p.clone(), n, write)),
                }
            }
        }
        for i in 0..places.len() {
            let (p, n, write) = &places[i];
            if p.steps.is_empty()
                || !matches!(n, 1 | 2 | 4 | 8)
                || !p.steps.iter().all(|s| matches!(s, Step::Index { .. } | Step::Off(_)))
                || base_reads(p).any(|r| writes.iter().any(|w| hits(*w, r)))
            {
                continue;
            }
            let Some((local, _)) = self.local(p.base) else { continue };
            let alone = places.iter().enumerate().all(|(j, (q, _, w))| {
                let same =
                    if via_pointer(q) { escaped[local] } else { self.local(q.base).is_none_or(|l| l.0 == local) };
                i == j || !same || !*write && !*w
            });
            let slot = self.frame.next_multiple_of(16);
            if !alone || slot + 16 > MAX_FRAME {
                continue;
            }
            self.locals.push((slot as u32, 8));
            escaped.push(false);
            self.frame = slot + 16;
            let reg = Lp { base: slot as u32, steps: [].into() };
            before.push(Op::Copy { d: reg.clone(), s: Val::P(p.clone()), n: *n });
            if *write {
                after.push(Op::Copy { d: p.clone(), s: Val::P(reg.clone()), n: *n });
            }
            for op in ops.iter_mut() {
                for a in accesses(op) {
                    match a {
                        A::Read(Val::P(q), m) | A::Write(q, m) if *q == *p && m == *n => *q = reg.clone(),
                        _ => {}
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        codegen::{ops, values::*},
        il::Bin,
    };

    fn reg(base: u32) -> Lp {
        Lp { base, steps: [].into() }
    }
    fn val(base: u32) -> Val {
        Val::P(reg(base))
    }
    const U: Num = Num { kind: Kind::U, size: 8 };

    /// Runs the blocks as they are. `None`: too many turns.
    fn run(blocks: &[Vec<Op<'static>>], frame: &mut [u64; 256]) -> Option<()> {
        let base: *mut u8 = frame.as_mut_ptr().cast();
        let get = |v: &Val, n: u8| match v {
            Val::C(c) => trunc(c.get(), n),
            Val::P(p) => unsafe { load(base.add(p.base as usize), n) },
            Val::M(_) => unreachable!(),
        };
        let mut b = 0u32;
        'blocks: for _ in 0..1000 {
            for op in &blocks[b as usize] {
                match op {
                    Op::Jump(t) => {
                        b = *t;
                        continue 'blocks;
                    }
                    Op::Switch { a, t, cases, other } => {
                        let x = get(a, t.size);
                        b = cases.iter().find(|c| c.0 == x).map_or(*other, |c| c.1);
                        continue 'blocks;
                    }
                    Op::Assert { a, expected, fail } => {
                        if (get(a, 1) != 0) != *expected {
                            b = *fail;
                            continue 'blocks;
                        }
                    }
                    Op::Return => return Some(()),
                    op => unsafe { ops::pure(op, base) },
                }
            }
        }
        None
    }

    /// Random loops: the same result once optimized. The registers are at 0 to 72, the counters at 40 and 48, two arrays
    /// of 16 elements at 128 and 256. The result depends on all of them.
    #[test]
    fn random_loops() {
        let mut seed = 7u64;
        let mut next = move |n: u32| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as u32 % n
        };
        let (mut moved, mut kept, mut failed) = (0, 0, 0);
        for round in 0..5000 {
            let end = 1 + next(20) as u128;
            // The address of the first array is sometimes taken.
            let pointer = next(2) == 0;
            let index = |next: &mut dyn FnMut(u32) -> u32| {
                let local = [40, 48, 48][next(3) as usize];
                let base = [128, 128, 256][next(3) as usize];
                let step =
                    if next(8) == 0 { Step::Off(8 * next(16) as usize) } else { Step::Index { local, stride: 8 } };
                if pointer && next(2) == 0 {
                    (Lp { base: 96, steps: [Step::Deref, step].into() }, local)
                } else {
                    (Lp { base, steps: [step].into() }, local)
                }
            };
            let mut body: Vec<Op<'static>> = vec![];
            for _ in 0..1 + next(7) {
                let (p, local) = index(&mut next);
                let free = |next: &mut dyn FnMut(u32) -> u32| 8 * next(5);
                let (d, x, y) = (free(&mut next), free(&mut next), free(&mut next));
                if next(2) == 0 {
                    let test = [56, 112, 120][next(3) as usize];
                    body.push(Op::Bin { op: Bin::Lt, t: U, u: U, d: reg(test), a: val(local), b: Val::c(16) });
                    body.push(Op::Assert { a: val(test), expected: true, fail: 3 + next(2) });
                }
                let op = [Bin::Add, Bin::Mul, Bin::Xor, Bin::And, Bin::Rem][next(5) as usize];
                let b = if next(3) == 0 { Val::c(1 + next(20) as u128) } else { val(y) };
                body.push(match next(6) {
                    0 => Op::Copy { d: p, s: val(x), n: 8 },
                    1 => Op::Copy { d: reg(d), s: Val::P(p), n: 8 },
                    2 | 3 => Op::Bin { op, t: U, u: U, d: p.clone(), a: Val::P(p), b },
                    4 => Op::Bin { op: Bin::Lt, t: U, u: U, d: reg(d), a: val(x), b },
                    _ => Op::Bin { op, t: U, u: U, d: reg(d), a: val(x), b },
                });
            }
            if next(8) == 0 {
                // The other counter moves too, but stays inside the arrays.
                body.push(Op::Bin { op: Bin::And, t: U, u: U, d: reg(48), a: val(40), b: Val::c(7) });
            }
            body.push(Op::Checked { op: Bin::Add, t: U, u: U, d: reg(40), f: reg(64), a: val(40), b: Val::c(1) });
            body.push(Op::Assert { a: val(64), expected: false, fail: 3 });
            body.push(Op::Bin { op: Bin::Lt, t: U, u: U, d: reg(72), a: val(40), b: Val::c(end) });
            let bool = Num { kind: Kind::U, size: 1 };
            body.push(Op::Switch { a: val(72), t: bool, cases: [(0, 2)].into(), other: 1 });
            let mut out = vec![];
            for i in 0..5 {
                out.push(Op::Bin { op: Bin::Xor, t: U, u: U, d: reg(80), a: val(80), b: val(i * 8) });
            }
            for i in 0..32 {
                out.push(Op::Bin { op: Bin::Mul, t: U, u: U, d: reg(80), a: val(80), b: Val::c(31) });
                out.push(Op::Bin { op: Bin::Add, t: U, u: U, d: reg(80), a: val(80), b: val(128 + i * 8) });
            }
            let mut fail = out.clone();
            fail.push(Op::Copy { d: reg(88), s: val(40), n: 8 });
            out.push(Op::Return);
            let mut other_fail = fail.clone();
            other_fail.push(Op::Bin { op: Bin::Add, t: U, u: U, d: reg(88), a: val(88), b: Val::c(1000) });
            other_fail.push(Op::Return);
            fail.push(Op::Return);
            // Is this counter always checked before it is used? It can then start outside the arrays.
            let checked = |local: u32| {
                for op in &body {
                    if let Op::Bin { op: Bin::Lt, a: Val::P(p), d, .. } = op
                        && p.base == local
                        && [56, 112, 120].contains(&d.base)
                    {
                        return true;
                    }
                    if accesses(&mut op.clone())
                        .iter()
                        .filter_map(lp_of)
                        .any(|p| p.steps.iter().any(|s| matches!(s, Step::Index { local: l, .. } if *l == local)))
                    {
                        return false;
                    }
                }
                false
            };
            let (from, other) = (if checked(40) { 18 } else { 3 }, if checked(48) { 24 } else { 16 });
            let mut start = vec![Op::Copy { d: reg(40), s: Val::c(next(from) as u128), n: 8 }];
            if pointer {
                start.push(Op::Addr { d: reg(96), p: reg(128), fat: false });
                // Adds zero, which the optimizer does not know.
                start.push(Op::Bin { op: Bin::Add, t: U, u: U, d: reg(96), a: val(96), b: val(104) });
            }
            start.push(Op::Jump(1));
            let blocks = vec![start, body, out, fail, other_fail];

            let mut ir = Ir {
                blocks: blocks.clone(),
                locals: (0..16).map(|i| (i * 8, 8)).chain([(128, 128), (256, 128)]).collect(),
                frame: 384,
                roots: vec![],
                inlined: vec![],
                weight: 0,
            };
            // The interpreter can enter the loop: nothing is known there.
            if next(3) == 0 {
                ir.roots.push((9, 1));
            }
            let mut first = [0u64; 256];
            for (i, x) in first.iter_mut().enumerate() {
                *x = if i < 10 { next(16) as u64 } else { (next(1 << 30) as u64) << 20 };
            }
            first[6] = next(other) as u64;
            first[13] = 0;
            for b in &mut ir.blocks {
                if let Some(Op::Return) = b.last() {
                    b.pop();
                    b.push(Op::Bin { op: Bin::Mul, t: U, u: U, d: reg(88), a: val(88), b: Val::c(1_000_003) });
                    b.push(Op::Bin { op: Bin::Xor, t: U, u: U, d: reg(0), a: val(80), b: val(88) });
                    b.push(Op::Return);
                }
            }
            let mut want = first;
            run(&ir.blocks, &mut want).expect("a short loop");
            let shape = ir.blocks.len();
            let text = format!("{:#?}", ir.blocks);
            ir.optimize(8);
            moved += (ir.frame > 384) as u32;
            kept += (ir.blocks.len() <= shape) as u32;
            failed += (want[11] != first[11].wrapping_mul(1_000_003)) as u32;
            let mut got = first;
            run(&ir.blocks, &mut got).expect("a short loop");
            assert_eq!(got[0], want[0], "round {round}: {text}\n{:#?}", ir.blocks);
        }
        // The program really covers the three cases.
        assert!(moved > 100 && kept > 300 && failed > 300, "{moved} {kept} {failed}");
    }
}
