//! What the tests, the masks and the conversions teach about the size of unsigned integers. A loop has often already
//! checked an index before it is used.
use std::collections::HashSet;

use super::{Fact, Facts, Ir, Src, Tracked, fits, trunc};
use crate::{
    codegen::{bytecode::*, values::*},
    il::Bin,
};

/// `(v, k, yes)`: the comparison means `v < k`, or its opposite if `yes` is false.
fn below<'a>(op: Bin, t: Num, a: &'a Val, b: &'a Val) -> Option<(&'a Lp, u128, bool)> {
    use Bin::*;
    let (op, p, c) = match (a, b) {
        (Val::P(p), Val::C(c)) => (op, p, c),
        (Val::C(c), Val::P(p)) => (
            match op {
                Lt => Gt,
                Le => Ge,
                Gt => Lt,
                Ge => Le,
                op => op,
            },
            p,
            c,
        ),
        _ => return None,
    };
    if t.kind != Kind::U || t.size > 8 || !p.steps.is_empty() {
        return None;
    }
    let k = trunc(c.get(), t.size);
    Some(match op {
        Lt => (p, k, true),
        Ge => (p, k, false),
        Le => (p, k + 1, true),
        Gt => (p, k + 1, false),
        _ => return None,
    })
}

/// Facts on one side of a jump.
pub(super) enum More {
    /// In addition to those of the block: copying them all would take longer than the rest.
    Add(Vec<Fact>),
    All(Vec<Fact>),
}

impl Facts {
    /// Smallest `k` known such that these bytes are less than `k`.
    fn limit(&self, at: u32, n: u32) -> Option<u128> {
        if let Some(Src::C(c)) = self.find(at, n) {
            return c.checked_add(1);
        }
        let of = |f: &Fact| if let Src::Below(k) = f.src { Some(k) } else { None };
        self.v.iter().filter(|f| f.at == at && f.n == n).filter_map(of).min()
    }
    fn limit_of(&self, v: &Val, t: Num) -> Option<u128> {
        match v {
            Val::C(c) => Some(trunc(c.get(), t.size) + 1),
            Val::P(p) if p.steps.is_empty() && t.kind == Kind::U && t.size <= 8 => self.limit(p.base, t.size as u32),
            _ => None,
        }
    }
    /// The bytes are now known to be less than `k`, and so are their copies.
    fn limited(&mut self, at: u32, n: u32, k: u128) {
        if k > self.top || self.limit(at, n).is_some_and(|l| l <= k) {
            return;
        }
        let copies: Vec<u32> =
            self.v.iter().filter(|f| f.n == n && f.src == Src::Slot(at)).map(|f| f.at).chain([at]).collect();
        self.v.retain(|f| !(f.n == n && copies.contains(&f.at) && matches!(f.src, Src::Below(_))));
        for at in copies {
            self.add(at, n, Src::Below(k));
        }
    }
    /// Is this value known to be impossible?
    pub(super) fn excludes(&self, at: u32, n: u32, c: u128) -> bool {
        self.v.iter().any(|f| f.at == at && f.n == n && f.src == Src::Not(c))
            || self.limit(at, n).is_some_and(|k| k <= c)
    }
    /// The boolean `at` is `yes`: what its computation says.
    pub(super) fn assume(&mut self, at: u32, yes: bool) {
        let test = self.v.iter().find_map(|f| match f.src {
            Src::Test { of, n, k, yes: when } if f.at == at => Some((of, n, k, when)),
            _ => None,
        });
        if let Some((of, n, k, when)) = test
            && when == yes
        {
            self.limited(of, n, k);
        }
    }
    /// Facts at the arrival of each normal jump of a block that ends with `op`, compared with those here.
    pub(super) fn after(&self, op: &mut Op<'_>, asked: &HashSet<u32>) -> Vec<(usize, More)> {
        let mut out = vec![];
        super::targets(op, |t, u| {
            if !u {
                out.push((*t as usize, More::Add(vec![])));
            }
        });
        // The jump follows a comparison: it tells on which side we are.
        if let Op::Switch { a: Val::P(p), t: Num { size: 0 | 1, .. }, cases, other } = op
            && p.steps.is_empty()
            && let [(c, to)] = &cases[..]
            && self.v.iter().any(|f| f.at == p.base && matches!(f.src, Src::Test { .. }))
        {
            let side = |yes| {
                let mut st = Facts { v: self.v.clone(), top: self.top };
                st.assume(p.base, yes);
                More::All(st.v)
            };
            return vec![(*to as usize, side(*c != 0)), (*other as usize, side(*c == 0))];
        }
        // Each side of a test of a value knows something about it.
        if let Op::Switch { a: Val::P(p), t, cases, other } = op
            && p.steps.is_empty()
            && matches!(t.size, 1 | 2 | 4 | 8)
            && asked.contains(&p.base)
            && let [(c, to)] = &cases[..]
            && to != other
        {
            let (c, n) = (trunc(*c, t.size), t.size as u32);
            let side = |src: Src| {
                let copies = self.v.iter().filter(|f| f.n == n && f.src == Src::Slot(p.base)).map(|f| f.at);
                More::Add(copies.chain([p.base]).map(|at| Fact { at, n, src: src.clone() }).collect())
            };
            return vec![(*to as usize, side(Src::C(c))), (*other as usize, side(Src::Not(c)))];
        }
        out
    }
    /// Result of a comparison already settled.
    pub(super) fn settled(&self, op: Bin, t: Num, a: &Val, b: &Val) -> Option<bool> {
        let (p, k, yes) = below(op, t, a, b)?;
        (self.limit(p.base, t.size as u32)? <= k).then_some(yes)
    }
    /// Can this operation overflow, given the size of its operands?
    pub(super) fn fits(&self, op: Bin, t: Num, u: Num, a: &Val, b: &Val) -> bool {
        fits(op, t, u, b)
            || t.kind == Kind::U && matches!(op, Bin::Add | Bin::Mul) && self.result(op, t, a, b).is_some()
    }
    /// Limit of the result of an operation, if it does not overflow.
    pub(super) fn result(&self, op: Bin, t: Num, a: &Val, b: &Val) -> Option<u128> {
        if t.kind != Kind::U || t.size > 8 {
            return None;
        }
        let full = 1u128 << (t.size as u32 * 8);
        let (x, y) = (self.limit_of(a, t), self.limit_of(b, t));
        let k = match op {
            Bin::Add => x? + y? - 1,
            Bin::Mul => (x? - 1) * (y? - 1) + 1,
            Bin::And => x.unwrap_or(full).min(y.unwrap_or(full)),
            // Remainder of a division: less than the divisor, if it is not zero.
            Bin::Rem => match b {
                Val::C(c) if trunc(c.get(), t.size) != 0 => trunc(c.get(), t.size),
                _ => return None,
            },
            _ => return None,
        };
        (k <= full).then_some(k)
    }
}

impl Ir<'_> {
    /// Adds what an instruction teaches about its result. `limit`: computed before it wrote anything.
    pub(super) fn bound(&self, op: &Op<'_>, limit: Option<u128>, st: &mut Facts, tr: &Tracked) {
        let own = |d: &Lp| d.steps.is_empty() && self.is_tracked(tr, d.base);
        match op {
            Op::Bin { op, t, d, a, b, .. } if op.is_cmp() && own(d) => {
                if let Some((p, k, yes)) = below(*op, *t, a, b)
                    && own(p)
                    && !(p.base..p.base + t.size as u32).contains(&d.base)
                {
                    st.add(d.base, 1, Src::Test { of: p.base, n: t.size as u32, k, yes });
                }
            }
            Op::Bin { t, d, .. } | Op::Checked { t, d, .. } if own(d) => {
                if let Some(k) = limit.filter(|k| *k < 1 << (t.size as u32 * 8)) {
                    st.limited(d.base, t.size as u32, k);
                }
            }
            Op::Conv { from, to, d, .. }
                if from.kind == Kind::U && to.kind != Kind::F && from.size < to.size && to.size <= 8 && own(d) =>
            {
                st.limited(d.base, to.size as u32, limit.unwrap_or(1 << (from.size as u32 * 8)));
            }
            Op::Assert { a: Val::P(p), expected, .. } if own(p) => st.assume(p.base, *expected),
            _ => {}
        }
    }
    pub(super) fn limit(&self, op: &Op<'_>, st: &Facts) -> Option<u128> {
        match op {
            Op::Bin { op, t, a, b, .. } | Op::Checked { op, t, a, b, .. } if !op.is_cmp() => st.result(*op, *t, a, b),
            Op::Conv { from, a, .. } => st.limit_of(a, *from),
            _ => None,
        }
    }
    /// Constants to which the unsigned integers are compared.
    pub(super) fn limits(&self) -> Vec<u128> {
        let mut v: Vec<u128> = self
            .blocks
            .iter()
            .flatten()
            .filter_map(|op| match op {
                Op::Bin { op, t, a, b, .. } => below(*op, *t, a, b).map(|b| b.1),
                _ => None,
            })
            .collect();
        v.sort();
        v.dedup();
        v
    }
}

/// Keeps in `old` what `new` says too. Two different constants leave the next limit of `limits`: a counter that starts
/// at 0 and is compared to 16 stays below 16. A limit then only disappears, so this ends. True if `old` changed.
pub(super) fn meet(old: &mut Vec<Fact>, new: &[Fact], limits: &[u128]) -> bool {
    // Both lists are nearly always in the same order: each search starts where the previous one ended.
    let mut at = 0;
    let mut said = |f: &Fact| {
        let (before, after) = new.split_at(at);
        let found = after.iter().position(|g| g == f).map(|i| at + i).or_else(|| before.iter().position(|g| g == f));
        at = found.map_or(at, |i| i + 1);
        found.is_some()
    };
    let Some(first) = old.iter().position(|f| !said(f)) else { return false };
    let st = Facts { v: new.to_vec(), top: 0 };
    let rest = old.split_off(first);
    let mut out = std::mem::take(old);
    let mut changed = false;
    for f in rest {
        if said(&f) {
            out.push(f);
            continue;
        }
        let k = match f.src {
            Src::Below(k) if st.limit(f.at, f.n).is_some_and(|l| l <= k) => {
                out.push(f);
                continue;
            }
            Src::C(c) if f.n <= 8 => st.limit(f.at, f.n).map(|l| l.max(trunc(c, f.n as u8) + 1)),
            _ => None,
        };
        changed = true;
        if let Some(k) = k.and_then(|k| limits.iter().find(|l| **l >= k)) {
            let f = Fact { src: Src::Below(*k), ..f };
            if !out.contains(&f) {
                out.push(f);
            }
        }
    }
    *old = out;
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    const U8: Num = Num { kind: Kind::U, size: 1 };
    fn reg(base: u32) -> Val {
        Val::P(Lp { base, steps: [].into() })
    }
    /// What is said of a number known to be less than `k` holds for all of them.
    #[test]
    fn all_small_numbers() {
        use Bin::*;
        for k in [1u128, 2, 15, 16, 17, 128, 255] {
            let st = Facts {
                v: vec![Fact { at: 0, n: 1, src: Src::Below(k) }, Fact { at: 1, n: 1, src: Src::Below(7) }],
                top: 0,
            };
            for c in [0u128, 1, 2, 7, 15, 16, 17, 127, 128, 241, 254, 255] {
                for op in [Lt, Le, Gt, Ge, Eq, Ne] {
                    let (ab, ba) = (st.settled(op, U8, &reg(0), &Val::c(c)), st.settled(op, U8, &Val::c(c), &reg(0)));
                    for x in 0..k {
                        assert!(ab.is_none_or(|r| arith(op, U8, x, c, U8).0 == r as u128), "{op:?} {k} {c} {x}");
                        assert!(ba.is_none_or(|r| arith(op, U8, c, x, U8).0 == r as u128), "{op:?} {k} {c} {x}");
                    }
                }
                for op in [Add, Mul, And, Rem, Sub] {
                    for (b, all) in [(Val::c(c), c..c + 1), (reg(1), 0..7)] {
                        let limit = st.result(op, U8, &reg(0), &b);
                        let fits = st.fits(op, U8, U8, &reg(0), &b);
                        for (x, y) in (0..k).flat_map(|x| all.clone().map(move |y| (x, y))) {
                            let (r, over) = arith(op, U8, x, y, U8);
                            assert!(limit.is_none_or(|l| r < l) && !(fits && over), "{op:?} {k} {x} {y}");
                        }
                    }
                }
            }
        }
        let st = Facts { v: vec![Fact { at: 0, n: 1, src: Src::Below(16) }], top: 0 };
        assert_eq!(st.settled(Lt, U8, &reg(0), &Val::c(16)), Some(true));
        assert_eq!(st.settled(Le, U8, &Val::c(16), &reg(0)), Some(false));
        assert_eq!(st.settled(Lt, U8, &reg(0), &Val::c(15)), None);
        assert!(st.fits(Add, U8, U8, &reg(0), &Val::c(240)) && !st.fits(Add, U8, U8, &reg(0), &Val::c(241)));
    }
    /// A limit only grows once, then disappears.
    #[test]
    fn where_paths_meet() {
        let is = |src| vec![Fact { at: 0, n: 8, src }];
        let go = |old, new| {
            let mut v = is(old);
            let changed = meet(&mut v, &is(new), &[4, 16]);
            (v.pop().map(|f| f.src), changed)
        };
        assert_eq!(go(Src::C(0), Src::C(0)), (Some(Src::C(0)), false));
        assert_eq!(go(Src::C(0), Src::C(3)), (Some(Src::Below(4)), true));
        assert_eq!(go(Src::C(4), Src::C(0)), (Some(Src::Below(16)), true));
        assert_eq!(go(Src::C(0), Src::C(16)), (None, true));
        assert_eq!(go(Src::Below(16), Src::Below(4)), (Some(Src::Below(16)), false));
        assert_eq!(go(Src::Below(4), Src::Below(16)), (None, true));
    }
}
