//! Several turns of a loop at a time, on vectors, before the loop itself.
//!
//! The packets only do turns that are certain to be ordinary: not the last one, without a panic, without an overlap
//! between what is read and what is written. In any doubt, they stop at the start of a turn, with the registers as the
//! loop would have left them, and the loop goes on alone: it is the only one to leave, to panic and to pause.
use std::collections::{BTreeMap, HashMap};

use cranelift_codegen::ir::{self, InstBuilder, Value, condcodes::IntCC, types::*};
use cranelift_frontend::Variable;

use super::{
    Gen, MEM, Op, int,
    turns::{Id, MAX_PARTS, Node, Plan, Sum, log_up, mirror},
    vectors::lanes,
};
use crate::{
    codegen::{
        bytecode::Ir,
        opt::{Tracked, targets},
        values::{Kind, Num},
    },
    il::Bin,
};

/// Loops done by packets: where they start, their blocks, and the number of the block where their turns come back.
pub(super) struct Packets {
    loops: BTreeMap<u32, (Plan, Vec<u32>, u32)>,
}
/// What the packets of a loop have already computed.
#[derive(Default)]
struct Known {
    /// At the first turn.
    first: HashMap<Id, Value>,
    /// Vectors that do not change.
    fixed: HashMap<Id, Value>,
    growing: HashMap<Id, (Variable, i64)>,
    /// Vectors of the current turns.
    now: HashMap<Id, Value>,
    /// Number of the turn from the start of the packets, and from the start of this one.
    turn: Option<Value>,
    ahead: usize,
    /// Anything but zero, or a negative number: these turns are not ordinary.
    any: Option<Value>,
    top: Option<Value>,
}
fn note(at: &mut Option<Value>, v: Value, g: &mut Gen<'_, '_>) {
    *at = Some(at.map_or(v, |o| g.b.ins().bor(o, v)));
}

impl<'db> Ir<'db> {
    /// Each of these loops takes the number of a block that does not exist yet, after the others.
    pub(super) fn packets(&mut self, tr: &Tracked, live: &[Vec<u64>], order: &[u32], rank: &[usize]) -> Packets {
        let mut heads = vec![];
        for (i, b) in order.iter().enumerate() {
            if let Some(op @ (Op::Switch { .. } | Op::Jump(_))) = self.blocks[*b as usize].last_mut() {
                targets(op, |t, _| {
                    if rank[*t as usize] <= i && !heads.contains(t) {
                        heads.push(*t);
                    }
                });
            }
        }
        let mut loops = BTreeMap::new();
        for h in heads {
            if let Some(inside) = self.innermost(h, order, rank)
                && let Some(plan) = self.plan(&inside, tr, &live[h as usize])
            {
                let again = (self.blocks.len() + loops.len()) as u32;
                loops.insert(h, (plan, inside, again));
            }
        }
        Packets { loops }
    }
}
impl Packets {
    /// For each added block, in order, the head of its loop.
    pub(super) fn heads(&self) -> Vec<u32> {
        let mut v: Vec<_> = self.loops.iter().map(|(h, l)| (l.2, *h)).collect();
        v.sort();
        v.into_iter().map(|l| l.1).collect()
    }
}

fn unsigned(size: u8) -> Num {
    Num { kind: Kind::U, size }
}

impl Gen<'_, '_> {
    /// If this block belongs to a loop done by packets, its turns come back after them. At the head, translates the packets,
    /// then starts the block.
    pub(super) fn packets(&mut self, p: &Packets, b: u32, src: &mut [Op<'_>]) {
        let Some((head, (plan, _, again))) = p.loops.iter().find(|l| l.1.1.contains(&b)) else { return };
        for op in src {
            targets(op, |t, _| {
                if t == head {
                    *t = *again;
                }
            });
        }
        if b == *head {
            let turns = self.blocks[*again as usize];
            self.run_packets(plan, b, turns);
            self.b.switch_to_block(turns);
        }
    }

    /// Number that a node gives at the first turn.
    fn first(&mut self, p: &Plan, k: &mut Known, id: Id) -> Value {
        if let Some(v) = k.first.get(&id) {
            return *v;
        }
        let n = p.size(id);
        let ty = int(n as usize).expect("integer");
        let v = match p.nodes[id] {
            Node::Const(c, _) => self.k(ty, c as u128),
            Node::Entry(at, n) => {
                let v = self.get(at, n as u32);
                self.fit(v, ty)
            }
            Node::Frame(at) => {
                let b = self.base;
                self.addi(b, at as usize)
            }
            Node::Load(a, _) => {
                let a = self.first(p, k, a);
                self.b.ins().load(ty, MEM, a, 0)
            }
            Node::Bin(op, t, a, b) => {
                let (x, y) = (self.first(p, k, a), self.first(p, k, b));
                if t.kind == Kind::F {
                    let (x, y) = (self.float(x), self.float(y));
                    let r = match op {
                        Bin::Add => self.b.ins().fadd(x, y),
                        Bin::Sub => self.b.ins().fsub(x, y),
                        Bin::Mul => self.b.ins().fmul(x, y),
                        _ => self.b.ins().fdiv(x, y),
                    };
                    self.bits(r)
                } else {
                    self.integers(op, t, x, y, false).0
                }
            }
            Node::Over(op, t, a, b) => {
                let (x, y) = (self.first(p, k, a), self.first(p, k, b));
                self.integers(op, t, x, y, true).1.expect("overflow")
            }
            Node::Widen(from, _, a) => {
                let x = self.first(p, k, a);
                if from.kind == Kind::I { self.b.ins().sextend(ty, x) } else { self.b.ins().uextend(ty, x) }
            }
            Node::Narrow(_, a) | Node::One(_, a) => {
                let x = self.first(p, k, a);
                self.fit(x, ty)
            }
            Node::Pick(c, a, b) => {
                let (c, x, y) = (self.first(p, k, c), self.first(p, k, a), self.first(p, k, b));
                self.b.ins().select(c, x, y)
            }
            Node::True => self.k(I8, 1),
            Node::Not(a) => {
                let (x, one) = (self.first(p, k, a), self.k(I8, 1));
                self.b.ins().bxor(x, one)
            }
            Node::Both(a, b) => {
                let (x, y) = (self.first(p, k, a), self.first(p, k, b));
                self.b.ins().band(x, y)
            }
        };
        k.first.insert(id, v);
        v
    }
    /// How many steps of `s` fit in `x`.
    fn steps(&mut self, x: Value, s: i64) -> Value {
        let s = s.unsigned_abs();
        if s.is_power_of_two() {
            let by = self.c(s.trailing_zeros() as i64);
            self.b.ins().ushr(x, by)
        } else {
            let s = self.c(s as i64);
            self.b.ins().udiv(x, s)
        }
    }
    /// How many turns before this number, now `x` and growing by `s`, leaves its type.
    fn room(&mut self, x: Value, t: Num, s: i64) -> Value {
        if s == 0 {
            return self.c(i64::MAX);
        }
        let bits = t.size as u32 * 8;
        let x = self.wide(x, t.kind == Kind::I);
        let (min, max) = match t.kind {
            Kind::I => (-1i64 << (bits - 1), !(-1i64 << (bits - 1))),
            _ => (0, (u64::MAX >> (64 - bits)) as i64),
        };
        let left = if s > 0 {
            let max = self.c(max);
            self.b.ins().isub(max, x)
        } else {
            let min = self.c(min);
            self.b.ins().isub(x, min)
        };
        self.steps(left, s)
    }
    /// Number of turns, from the first, during which this condition is certainly `want`.
    fn bound(&mut self, p: &Plan, k: &mut Known, id: Id, want: bool) -> Value {
        let (zero, always) = (self.c(0), self.c(i64::MAX));
        match p.nodes[id] {
            Node::Not(a) => self.bound(p, k, a, !want),
            Node::Bin(op, t, a, b) if p.step(a) != 0 || p.step(b) != 0 => {
                let (op, a, b) = if p.step(a) == 0 { (mirror(op), b, a) } else { (op, a, b) };
                let op = match (op, want) {
                    (op, true) => op,
                    (Bin::Eq, _) => Bin::Ne,
                    (Bin::Ne, _) => Bin::Eq,
                    (Bin::Lt, _) => Bin::Ge,
                    (Bin::Le, _) => Bin::Gt,
                    (Bin::Gt, _) => Bin::Le,
                    (_, _) => Bin::Lt,
                };
                let s = p.step(a);
                let signed = t.kind == Kind::I;
                let (x0, y0) = (self.first(p, k, a), self.first(p, k, b));
                let (x, y) = (self.wide(x0, signed), self.wide(y0, signed));
                let (less, more) = if signed {
                    (IntCC::SignedLessThan, IntCC::SignedGreaterThan)
                } else {
                    (IntCC::UnsignedLessThan, IntCC::UnsignedGreaterThan)
                };
                // Towards the limit: the turns that stay on this side of it.
                let (near, left) = if s > 0 {
                    (self.b.ins().icmp(less, x, y), self.b.ins().isub(y, x))
                } else {
                    (self.b.ins().icmp(more, x, y), self.b.ins().isub(x, y))
                };
                let near_by = self.steps(left, s);
                let far_by = self.room(x0, t, s);
                match (op, s > 0) {
                    (Bin::Lt | Bin::Le, true) | (Bin::Gt | Bin::Ge, false) => self.b.ins().select(near, near_by, zero),
                    (Bin::Ne, _) => {
                        let same = self.b.ins().icmp(IntCC::Equal, x, y);
                        let far = self.b.ins().select(same, zero, far_by);
                        self.b.ins().select(near, near_by, far)
                    }
                    // Away from it: only the first turn matters, as long as the number stays in its type.
                    _ => {
                        let now = self.integers(op, t, x0, y0, false).0;
                        self.b.ins().select(now, far_by, zero)
                    }
                }
            }
            Node::Over(op, t, a, b) if p.step(a) != 0 || p.step(b) != 0 => {
                let (x, y) = (self.first(p, k, a), self.first(p, k, b));
                let (sa, sb) = (p.step(a), p.step(b));
                let s = match op {
                    Bin::Add => sa + sb,
                    Bin::Sub => sa - sb,
                    _ => sa.saturating_mul(p.constant(b).expect("factor") as i64),
                };
                let (r, o) = self.integers(op, t, x, y, true);
                let mut n = self.room(r, t, s);
                for (v, s) in [(x, sa), (y, sb)] {
                    if s != 0 {
                        let m = self.room(v, t, s);
                        n = self.b.ins().umin(n, m);
                    }
                }
                self.b.ins().select(o.expect("overflow"), zero, n)
            }
            _ => {
                let v = self.first(p, k, id);
                let (yes, no) = if want { (always, zero) } else { (zero, always) };
                self.b.ins().select(v, yes, no)
            }
        }
    }

    /// The same number in all the lanes.
    fn all(&mut self, p: &Plan, c: u64) -> Value {
        let n = p.lane as usize;
        let bytes: Vec<u8> = (0..16).map(|i| c.to_le_bytes()[i % n]).collect();
        let c = self.k(I8X16, u128::from_le_bytes(bytes.try_into().expect("16 bytes")));
        self.view(c, lanes(int(n).expect("lane")))
    }
    fn shifted(&mut self, v: Value, op: Bin, signed: bool, by: u32) -> Value {
        let by = self.b.ins().iconst(I32, by as i64);
        match (op, signed) {
            (Bin::Shl, _) => self.b.ins().ishl(v, by),
            (_, true) => self.b.ins().sshr(v, by),
            _ => self.b.ins().ushr(v, by),
        }
    }
    /// Vectors that the turns only read, and the first of those that grow.
    fn prepare(&mut self, p: &Plan, k: &mut Known) {
        let lane = int(p.lane as usize).expect("lane");
        for id in &p.fixed {
            let v = if p.is_bool(*id) {
                let v = self.first(p, k, *id);
                let v = self.fit(v, lane);
                let v = self.b.ins().ineg(v);
                self.b.ins().splat(lanes(lane), v)
            } else if let Some(c) = p.constant(*id) {
                self.all(p, c)
            } else {
                let v = self.first(p, k, *id);
                self.b.ins().splat(lanes(lane), v)
            };
            k.fixed.insert(*id, v);
        }
        for (id, s) in &p.growing {
            let v = self.first(p, k, *id);
            let v = self.b.ins().splat(lanes(lane), v);
            let n = p.lane as usize;
            let mut bytes = [0u8; 16];
            for i in 0..16 / n {
                bytes[i * n..][..n].copy_from_slice(&s.wrapping_mul(i as i64).to_le_bytes()[..n]);
            }
            let c = self.k(I8X16, u128::from_le_bytes(bytes));
            let c = self.view(c, lanes(lane));
            let v = self.b.ins().iadd(v, c);
            let var = self.b.declare_var(lanes(lane));
            self.b.def_var(var, v);
            k.growing.insert(*id, (var, *s));
        }
        for a in p.loads.iter().map(|l| if let Node::Load(a, _) = p.nodes[*l] { a } else { unreachable!() }) {
            self.first(p, k, a);
        }
        for s in &p.stores {
            self.first(p, k, s.to);
        }
    }
    /// Where the current turns read or write, for an access that starts there.
    fn place(&mut self, p: &Plan, k: &mut Known, a: Id) -> (Value, i32) {
        let (from, turn) = (self.first(p, k, a), k.turn.expect("turn"));
        let o = self.muli(turn, p.lane as usize);
        (self.b.ins().iadd(from, o), (k.ahead * p.lane as usize) as i32)
    }
    /// Vector of a node for the current turns; a mask if it is a boolean.
    fn lanes_at(&mut self, p: &Plan, k: &mut Known, id: Id) -> Value {
        if let Some(v) = k.fixed.get(&id).or(k.now.get(&id)) {
            return *v;
        }
        let ty = lanes(int(p.lane as usize).expect("lane"));
        let bits = p.lane as u32 * 8;
        let v = if let Some((var, s)) = k.growing.get(&id) {
            let (v, s) = (self.b.use_var(*var), *s);
            if k.ahead == 0 {
                v
            } else {
                let c = self.all(p, s.wrapping_mul(k.ahead as i64) as u64);
                self.b.ins().iadd(v, c)
            }
        } else {
            match p.nodes[id] {
                Node::Load(a, _) => {
                    let (a, o) = self.place(p, k, a);
                    self.b.ins().load(ty, MEM, a, o)
                }
                Node::Bin(op, t, a, b) => {
                    let x = self.lanes_at(p, k, a);
                    let c = p.constant(b).filter(|_| t.kind != Kind::F);
                    match (op, c) {
                        (Bin::Shl | Bin::Shr, Some(c)) => self.shifted(x, op, t.kind == Kind::I, c as u32),
                        (Bin::Mul, Some(c)) if c.count_ones() == 1 => {
                            self.shifted(x, Bin::Shl, false, c.trailing_zeros())
                        }
                        (Bin::Mul, Some(c)) if c.count_ones() == 2 => {
                            let (lo, hi) = (c.trailing_zeros(), c.ilog2());
                            let lo = if lo == 0 { x } else { self.shifted(x, Bin::Shl, false, lo) };
                            let hi = self.shifted(x, Bin::Shl, false, hi);
                            self.b.ins().iadd(lo, hi)
                        }
                        // By a power of two.
                        (Bin::Div | Bin::Rem, Some(c)) => {
                            let n = c.trailing_zeros();
                            let rest = self.all(p, c - 1);
                            let signed = t.kind == Kind::I;
                            // A negative number is rounded towards zero.
                            let bias = (signed && n > 0).then(|| {
                                let v = self.shifted(x, Bin::Shr, true, bits - 1);
                                self.shifted(v, Bin::Shr, false, bits - n)
                            });
                            let x = bias.map_or(x, |b| self.b.ins().iadd(x, b));
                            if op == Bin::Div {
                                self.shifted(x, Bin::Shr, signed, n)
                            } else {
                                let r = self.b.ins().band(x, rest);
                                bias.map_or(r, |b| self.b.ins().isub(r, b))
                            }
                        }
                        _ => {
                            let y = self.lanes_at(p, k, b);
                            let r = self.lanewise(op, t, x, y);
                            self.view(r, ty)
                        }
                    }
                }
                Node::One(_, a) => {
                    let (x, one) = (self.lanes_at(p, k, a), self.all(p, 1));
                    self.b.ins().band(x, one)
                }
                Node::Pick(c, a, b) => {
                    let (c, x, y) = (self.lanes_at(p, k, c), self.lanes_at(p, k, a), self.lanes_at(p, k, b));
                    self.b.ins().bitselect(c, x, y)
                }
                Node::Not(a) => {
                    let x = self.lanes_at(p, k, a);
                    self.b.ins().bnot(x)
                }
                Node::Both(a, b) => {
                    let (x, y) = (self.lanes_at(p, k, a), self.lanes_at(p, k, b));
                    self.b.ins().band(x, y)
                }
                _ => unreachable!("accepted by the plan"),
            }
        };
        k.now.insert(id, v);
        v
    }
    fn masked(&mut self, p: &Plan, k: &mut Known, v: Value, when: Id) -> Value {
        if p.nodes[when] == Node::True {
            return v;
        }
        let m = self.lanes_at(p, k, when);
        self.b.ins().band(v, m)
    }
    /// Notes the turns where the program panics, or may panic.
    fn check(&mut self, p: &Plan, k: &mut Known, (when, cond, want): (Id, Id, bool)) {
        let bits = p.lane as u32 * 8;
        let Node::Over(op, t, a, b) = p.nodes[cond] else {
            let m = self.lanes_at(p, k, cond);
            let m = if want { self.b.ins().bnot(m) } else { m };
            let m = self.masked(p, k, m, when);
            return note(&mut k.any, m, self);
        };
        let signed = t.kind == Kind::I;
        let x = self.lanes_at(p, k, a);
        if op == Bin::Mul {
            // Small enough for this factor, whatever it is.
            let n = bits - log_up(p.constant(b).expect("factor"));
            let (x, n) = self.centered(p, x, signed, n);
            let high = self.all(p, high(n));
            let m = self.b.ins().band(x, high);
            let m = self.masked(p, k, m, when);
            return note(&mut k.any, m, self);
        }
        let y = self.lanes_at(p, k, b);
        let r = self.lanewise(op, unsigned(t.size), x, y);
        // The sign of these says if it overflowed.
        let m = match (op, signed) {
            (Bin::Add, false) => {
                let (both, one) = (self.b.ins().band(x, y), self.b.ins().bor(x, y));
                let lost = self.b.ins().band_not(one, r);
                self.b.ins().bor(both, lost)
            }
            (Bin::Add, true) => {
                let (u, v) = (self.b.ins().bxor(x, r), self.b.ins().bxor(y, r));
                self.b.ins().band(u, v)
            }
            (_, false) => {
                let (borrow, differ) = (self.b.ins().band_not(y, x), self.b.ins().bxor(x, y));
                let kept = self.b.ins().band_not(r, differ);
                self.b.ins().bor(borrow, kept)
            }
            (_, true) => {
                let (u, v) = (self.b.ins().bxor(x, y), self.b.ins().bxor(x, r));
                self.b.ins().band(u, v)
            }
        };
        let m = self.masked(p, k, m, when);
        note(&mut k.top, m, self);
    }
    /// Number of less than `n` bits, signed or not, as a number that is never negative and its number of bits.
    fn centered(&mut self, p: &Plan, x: Value, signed: bool, n: u32) -> (Value, u32) {
        if !signed {
            return (x, n);
        }
        let half = self.all(p, 1 << (n - 1));
        (self.b.ins().iadd(x, half), n)
    }
    /// Adds the values of the current turns to a register.
    fn accumulate(&mut self, p: &Plan, k: &mut Known, s: &Sum, mut to: Value, strip: u32) -> Value {
        for (when, v) in &s.parts {
            let v = self.lanes_at(p, k, *v);
            let v = self.masked(p, k, v, *when);
            if let Some(kind) = s.checked {
                // So small that a packet of turns cannot overflow.
                let n = s.n as u32 * 8 - strip - log_up(MAX_PARTS as u64);
                let (small, n) = self.centered(p, v, kind == Kind::I, if kind == Kind::I { n - 2 } else { n });
                let high = self.all(p, high(n));
                let m = self.b.ins().band(small, high);
                note(&mut k.any, m, self);
            }
            to = self.lanewise(s.op, unsigned(s.n), to, v);
        }
        to
    }

    fn run_packets(&mut self, p: &Plan, head: u32, turns: ir::Block) {
        let lane = int(p.lane as usize).expect("lane");
        let per = 16 / p.lane as usize;
        let size = p.stores.len() + p.checks.len() + p.sums.len() + p.nodes.len() / 8;
        let copies = if size <= 6 { 4 } else { 2 };
        let width = per * copies;
        // Turns done without a pause. The checked sums count on it.
        let strip = if p.lane == 4 { 10u32 } else { 12 };
        let mut k = Known::default();

        // How many turns? Most short loops give up after the first test, that of the end of the loop.
        let (enough, go) = (self.c(width as i64), self.b.create_block());
        let mut n: Option<Value> = None;
        for (i, (cond, want)) in p.bounds.iter().rev().enumerate() {
            let m = self.bound(p, &mut k, *cond, *want);
            n = Some(n.map_or(m, |n| self.b.ins().umin(n, m)));
            if i == 0 {
                let more = self.b.create_block();
                let few = self.b.ins().icmp(IntCC::UnsignedLessThan, m, enough);
                self.b.ins().brif(few, turns, &[], more, &[]);
                self.b.switch_to_block(more);
            }
        }
        let mut n = n.expect("bounds");
        for (id, kind) in &p.limits {
            let x = self.first(p, &mut k, *id);
            let m = self.room(x, Num { kind: *kind, size: p.size(*id) }, p.step(*id));
            n = self.b.ins().umin(n, m);
        }
        let most = self.c(1 << strip);
        let n = self.b.ins().umin(n, most);
        let whole = self.c(-(width as i64));
        let mut n = self.b.ins().band(n, whole);
        // A signed sum that could overflow on the way.
        for s in p.sums.iter().filter(|s| s.checked == Some(Kind::I)) {
            let x = self.get(s.at, s.n as u32);
            let x = self.wide(x, true);
            let half = self.c(1 << (s.n as u32 * 8 - 2));
            let (x, limit) = (self.b.ins().iadd(x, half), self.b.ins().iadd(half, half));
            let small = self.b.ins().icmp(IntCC::UnsignedLessThan, x, limit);
            let zero = self.c(0);
            n = self.b.ins().select(small, n, zero);
        }
        self.b.ins().brif(n, go, &[], turns, &[]);
        self.b.switch_to_block(go);

        for ((a, na), (b, nb)) in &p.apart {
            let (x, y) = (self.first(p, &mut k, *a), self.first(p, &mut k, *b));
            let mut ends = [(x, *a, *na), (y, *b, *nb)].map(|(x, a, size)| {
                let s = p.step(a);
                let way = self.muli(n, s.unsigned_abs() as usize);
                let size = self.c(size as i64);
                // Wide enough, whatever the direction.
                let (from, to) = if s < 0 { (self.b.ins().isub(x, way), x) } else { (x, self.b.ins().iadd(x, way)) };
                (from, self.b.ins().iadd(to, size))
            });
            // With the same step, the last turn stops before one more step.
            if p.step(*a) == p.step(*b) && *na == *nb && p.step(*a) == *na as i64 {
                let way = self.muli(n, *na as usize);
                ends = [(x, self.b.ins().iadd(x, way)), (y, self.b.ins().iadd(y, way))];
            }
            let before = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, ends[0].1, ends[1].0);
            let after = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, ends[1].1, ends[0].0);
            let apart = self.b.ins().bor(before, after);
            let next = self.b.create_block();
            self.b.ins().brif(apart, next, &[], turns, &[]);
            self.b.switch_to_block(next);
        }
        self.prepare(p, &mut k);
        // What the registers will have to hold, from the first turn on.
        let starts: Vec<Value> = p.counters.iter().map(|(at, n, _)| self.get(*at, *n as u32)).collect();
        let lasts: Vec<Value> = p.lasts.iter().map(|(_, _, id)| self.first(p, &mut k, *id)).collect();
        let turn = self.b.declare_var(I64);
        let zero = self.c(0);
        self.b.def_var(turn, zero);
        let sums: Vec<Variable> = p
            .sums
            .iter()
            .map(|s| {
                let var = self.b.declare_var(lanes(lane));
                let v = self.all(p, if s.op == Bin::And { u64::MAX } else { 0 });
                self.b.def_var(var, v);
                var
            })
            .collect();
        let (body, done) = (self.b.create_block(), self.b.create_block());
        #[cfg(test)]
        {
            let a = self.c(tests::RUN.as_ptr() as i64);
            let v = self.b.ins().load(I64, MEM, a, 0);
            let v = self.addi(v, 1);
            self.b.ins().store(MEM, v, a, 0);
        }
        self.b.ins().jump(body, &[]);
        self.b.switch_to_block(body);

        let now = self.b.use_var(turn);
        k.turn = Some(now);
        let mut to: Vec<Value> = sums.iter().map(|v| self.b.use_var(*v)).collect();
        let mut writes = vec![];
        for i in 0..copies {
            k.ahead = i * per;
            k.now.clear();
            for c in &p.checks {
                self.check(p, &mut k, *c);
            }
            for (s, to) in p.sums.iter().zip(&mut to) {
                *to = self.accumulate(p, &mut k, s, *to, strip);
            }
            for s in &p.stores {
                let v = self.lanes_at(p, &mut k, s.value);
                let (a, o) = self.place(p, &mut k, s.to);
                writes.push((v, a, o));
            }
        }
        let sign = k.top.map(|t| {
            let sign = self.all(p, 1 << (p.lane as u32 * 8 - 1));
            self.b.ins().band(t, sign)
        });
        if let Some(s) = sign {
            note(&mut k.any, s, self);
        }
        if let Some(bad) = k.any {
            let bad = self.b.ins().vany_true(bad);
            let fine = self.b.create_block();
            self.b.ins().brif(bad, done, &[], fine, &[]);
            self.b.switch_to_block(fine);
        }
        for (v, a, o) in writes {
            self.b.ins().store(MEM, v, a, o);
        }
        for (var, v) in sums.iter().zip(to) {
            self.b.def_var(*var, v);
        }
        for (id, _) in &p.growing {
            let (var, s) = k.growing[id];
            let (v, c) = (self.b.use_var(var), self.all(p, s.wrapping_mul(width as i64) as u64));
            let v = self.b.ins().iadd(v, c);
            self.b.def_var(var, v);
        }
        let next = self.addi(now, width);
        self.b.def_var(turn, next);
        let more = self.b.ins().icmp(IntCC::UnsignedLessThan, next, n);
        self.b.ins().brif(more, body, &[], done, &[]);

        // The registers, as the loop would have left them.
        self.b.switch_to_block(done);
        let count = self.b.use_var(turn);
        let some = self.b.create_block();
        self.b.ins().brif(count, some, &[], turns, &[]);
        self.b.switch_to_block(some);
        let mut results = vec![];
        for (s, var) in p.sums.iter().zip(&sums) {
            let v = self.b.use_var(*var);
            let mut r = self.b.ins().extractlane(v, 0);
            for i in 1..per {
                let x = self.b.ins().extractlane(v, i as u8);
                r = self.integers(s.op, unsigned(s.n), r, x, false).0;
            }
            let old = self.get(s.at, s.n as u32);
            let checked = s.checked == Some(Kind::U);
            let (r, o) = self.integers(s.op, unsigned(s.n), old, r, checked);
            if let Some(o) = o {
                // The loop will find where.
                let fine = self.b.create_block();
                self.b.ins().brif(o, turns, &[], fine, &[]);
                self.b.switch_to_block(fine);
            }
            results.push((s.at, s.n, r));
        }
        for ((at, size, s), from) in p.counters.iter().zip(starts) {
            results.push((*at, *size, self.grown(from, count, *s)));
        }
        let one = self.c(1);
        let last = self.b.ins().isub(count, one);
        for ((at, size, id), from) in p.lasts.iter().zip(lasts) {
            results.push((*at, *size, self.grown(from, last, p.step(*id))));
        }
        for (at, size, v) in results {
            self.set(at, size as u32, v);
        }
        let all = self.b.create_block();
        let stopped = self.b.ins().icmp(IntCC::UnsignedLessThan, count, n);
        self.b.ins().brif(stopped, turns, &[], all, &[]);
        self.b.switch_to_block(all);
        let live = self.alive(&self.live[head as usize]);
        self.pause(live);
        self.b.ins().jump(self.blocks[head as usize], &[]);
    }
    /// The number `from` after this many steps.
    fn grown(&mut self, from: Value, turns: Value, s: i64) -> Value {
        let ty = self.b.func.dfg.value_type(from);
        let s = self.c(s);
        let way = self.b.ins().imul(turns, s);
        let way = self.fit(way, ty);
        self.b.ins().iadd(from, way)
    }
}
/// The bits from `n` on.
fn high(n: u32) -> u64 {
    u64::MAX.checked_shl(n).unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

    use crate::{
        codegen::{bytecode::*, ops, values::*},
        il::Bin,
    };

    /// Times the packets of a loop started.
    pub static RUN: AtomicU64 = AtomicU64::new(0);

    fn reg(base: u32) -> Lp {
        Lp { base, steps: [].into() }
    }
    fn val(base: u32) -> Val {
        Val::P(reg(base))
    }
    const U: Num = Num { kind: Kind::U, size: 8 };
    const BOOL: Num = Num { kind: Kind::U, size: 1 };
    /// Registers: three addresses, the results, the counter and its end, then what a turn computes.
    const PLACES: [u32; 3] = [0, 16, 32];
    const OUT: u32 = 48;
    const COUNTER: u32 = 64;
    const END: u32 = 80;
    const SUMS: [u32; 2] = [96, 112];
    /// The counter of the previous turn.
    const LAST: u32 = 128;
    const TEMPS: u32 = 144;
    const FRAME: usize = 64;

    /// Runs the blocks as they are.
    fn run(blocks: &[Vec<Op<'static>>], frame: &mut [u128]) {
        let base: *mut u8 = frame.as_mut_ptr().cast();
        let get = |v: &Val, n: u8| match v {
            Val::C(c) => trunc(c.get(), n),
            Val::P(p) => unsafe { load(base.add(p.base as usize), n) },
            Val::M(_) => unreachable!(),
        };
        let mut b = 0;
        'blocks: loop {
            for op in &blocks[b as usize] {
                match op {
                    Op::Jump(t) => b = *t,
                    Op::Switch { a, t, cases, other } => {
                        let x = get(a, t.size);
                        b = cases.iter().find(|c| c.0 == x).map_or(*other, |c| c.1);
                    }
                    Op::Assert { a, expected, fail } => {
                        if (get(a, 1) != 0) == *expected {
                            continue;
                        }
                        b = *fail;
                    }
                    Op::Return => return,
                    op => {
                        unsafe { ops::pure(op, base) };
                        continue;
                    }
                }
                continue 'blocks;
            }
        }
    }

    struct Dice(u64);
    impl Dice {
        fn up_to(&mut self, n: u32) -> u32 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) as u32 % n
        }
        fn one_in(&mut self, n: u32) -> bool {
            self.up_to(n) == 0
        }
        fn of<T: Copy>(&mut self, v: &[T]) -> T {
            v[self.up_to(v.len() as u32) as usize]
        }
    }

    /// The body of a loop under construction.
    struct Body {
        t: Num,
        ops: Vec<Op<'static>>,
        /// Registers that hold a number, or a boolean.
        nums: Vec<u32>,
        bools: Vec<u32>,
        free: u32,
    }
    impl Body {
        fn temp(&mut self) -> Lp {
            self.free += 16;
            reg(self.free - 16)
        }
        fn add(&mut self, d: &mut Dice) {
            let t = self.t;
            let a = val(d.of(&self.nums));
            let c = d.of(&[1, 2, 3, 5, 8, 100]);
            let b = if d.one_in(2) { Val::c(c) } else { val(d.of(&self.nums)) };
            let to = self.temp();
            match d.up_to(8) {
                0 | 1 => {
                    let op = d.of(&[Bin::Add, Bin::Sub, Bin::Mul, Bin::And, Bin::Or, Bin::Xor]);
                    self.nums.push(to.base);
                    self.ops.push(Op::Bin { op, t, u: t, d: to, a, b });
                }
                2 | 3 => {
                    let (op, f) = (d.of(&[Bin::Add, Bin::Add, Bin::Sub, Bin::Mul]), self.temp());
                    let b = if op == Bin::Mul { Val::c(c) } else { b };
                    self.nums.push(to.base);
                    self.ops.push(Op::Checked { op, t, u: t, d: to, f: f.clone(), a, b });
                    self.ops.push(Op::Assert { a: Val::P(f), expected: false, fail: 5 });
                }
                4 => {
                    let op = d.of(&[Bin::Div, Bin::Rem, Bin::Shl, Bin::Shr]);
                    let c = if matches!(op, Bin::Shl | Bin::Shr) { d.up_to(8) } else { d.of(&[1, 2, 4, 64]) };
                    self.nums.push(to.base);
                    self.ops.push(Op::Bin { op, t, u: t, d: to, a, b: Val::c(c as u128) });
                }
                5 if !self.bools.is_empty() => {
                    let a = val(d.of(&self.bools));
                    self.nums.push(to.base);
                    self.ops.push(Op::Conv { from: BOOL, to: Num { kind: Kind::U, ..t }, d: to, a });
                }
                6 if self.bools.len() > 1 => {
                    let (a, b) = (val(d.of(&self.bools)), val(d.of(&self.bools)));
                    self.bools.push(to.base);
                    let op = d.of(&[Bin::And, Bin::Or]);
                    self.ops.push(Op::Bin { op, t: BOOL, u: BOOL, d: to, a, b });
                }
                _ => {
                    let op = d.of(&[Bin::Eq, Bin::Ne, Bin::Lt, Bin::Le, Bin::Gt, Bin::Ge]);
                    self.bools.push(to.base);
                    self.ops.push(Op::Bin { op, t, u: t, d: to, a, b });
                }
            }
        }
        /// Changes one of the results.
        fn sum(&mut self, d: &mut Dice, at: u32, op: Bin) {
            let (t, a, b) = (self.t, val(at), val(d.of(&self.nums)));
            if op != Bin::Add || d.one_in(3) {
                self.ops.push(Op::Bin { op, t, u: t, d: reg(at), a, b });
            } else {
                let (to, f) = (self.temp(), self.temp());
                let b = if d.one_in(4) { Val::c(1) } else { b };
                self.ops.push(Op::Checked { op, t, u: t, d: to.clone(), f: f.clone(), a, b });
                self.ops.push(Op::Assert { a: Val::P(f), expected: false, fail: 5 });
                self.ops.push(Op::Copy { d: reg(at), s: Val::P(to), n: t.size as usize });
            }
        }
    }

    /// Random loops: the same result, the same writes and the same panics as in the interpreter.
    #[test]
    fn random_loops() {
        let mut d = Dice(11);
        let (mut panics, before) = (0, RUN.load(Relaxed));
        for round in 0..4000 {
            let size = d.of(&[1u8, 2, 4, 4, 8, 8, 8]);
            let t = Num { kind: d.of(&[Kind::U, Kind::U, Kind::I]), size };
            let n = size as usize;
            let mut body = Body { t, ops: vec![], nums: vec![], bools: vec![], free: TEMPS };

            // The counter: an index or an address, up or down.
            let long = d.one_in(50);
            let turns = if long { d.of(&[1030u32, 9000]) } else { d.of(&[1, 7, 40, 65, 129, 200]) };
            let step = d.of(&[1i64, 1, 1, 2, -1]);
            let walk = step == 1 && d.one_in(4);
            let way = if walk { n as i64 } else { step };
            let start = if step < 0 { turns as i64 + 1 } else { 1 };
            let mut end = start + turns as i64 * step;
            let same = d.one_in(3) || walk;
            if !same && !d.one_in(4) {
                end += d.up_to(2) as i64;
            }
            let index = |place: u32, off: usize| {
                let to = if walk { Step::Off(0) } else { Step::Index { local: COUNTER, stride: n } };
                let base = if walk { COUNTER } else { PLACES[place as usize] };
                Lp { base, steps: [Step::Deref, to, Step::Off(off * n)].into() }
            };
            for _ in 0..1 + d.up_to(2) {
                let (to, from) = (body.temp(), index(d.up_to(2), d.up_to(2) as usize));
                body.nums.push(to.base);
                body.ops.push(Op::Copy { d: to, s: Val::P(from), n });
            }
            if !walk && d.one_in(2) {
                let to = body.temp();
                body.nums.push(to.base);
                body.ops.push(Op::Conv { from: U, to: t, d: to, a: val(COUNTER) });
            }
            if !walk && d.one_in(3) {
                // Checked access; rarely out of bounds before the end.
                let (to, len) = (body.temp(), if d.one_in(4) { 30 } else { 20_000 });
                body.ops.push(Op::Bin { op: Bin::Lt, t: U, u: U, d: to.clone(), a: val(COUNTER), b: Val::c(len) });
                body.ops.push(Op::Assert { a: Val::P(to), expected: true, fail: 6 });
            }
            for _ in 0..d.up_to(5) {
                body.add(&mut d);
            }
            if d.one_in(4) {
                // True for small numbers.
                let (to, a) = (body.temp(), val(d.of(&body.nums)));
                let most = Val::c(trunc(u128::MAX, size) >> d.of(&[1, 2, 4]));
                body.ops.push(Op::Bin { op: Bin::Le, t, u: t, d: to.clone(), a, b: most });
                body.ops.push(Op::Assert { a: Val::P(to), expected: true, fail: 6 });
            }
            let lagging = d.one_in(4);
            if lagging {
                body.ops.push(Op::Copy { d: reg(LAST), s: val(COUNTER), n: 8 });
            }
            let stores = !walk && d.one_in(2);
            if stores {
                let s = val(d.of(&body.nums));
                body.ops.push(Op::Copy { d: index(2, 0), s, n });
            }
            let op = d.of(&[Bin::Add, Bin::Add, Bin::Xor, Bin::Or, Bin::And]);
            if !stores || d.one_in(3) {
                body.sum(&mut d, SUMS[0], op);
            }
            // The end of a turn, sometimes twice, after a choice.
            let next = body.temp();
            let mut close = vec![
                Op::Bin { op: Bin::Add, t: U, u: U, d: next.clone(), a: val(COUNTER), b: Val::c(way as u64 as u128) },
                Op::Copy { d: reg(COUNTER), s: Val::P(next.clone()), n: 8 },
            ];
            let test = body.temp();
            let (op, leave) = match (same, step > 0) {
                (true, _) => (Bin::Eq, 1),
                (_, true) => (Bin::Lt, 0),
                _ => (Bin::Gt, 0),
            };
            close.push(Op::Bin { op, t: U, u: U, d: test.clone(), a: Val::P(next), b: val(END) });
            close.push(Op::Switch { a: Val::P(test), t: BOOL, cases: [(leave, 4)].into(), other: 1 });
            let mut maybe = vec![Op::Unreachable];
            let twice = d.one_in(2);
            if d.one_in(2) && !body.bools.is_empty() {
                let (a, no) = (val(d.of(&body.bools)), if twice { 3 } else { 2 });
                let mut ops = std::mem::take(&mut body.ops);
                ops.push(Op::Switch { a, t: BOOL, cases: [(0, no)].into(), other: 7 });
                let op = d.of(&[Bin::Add, Bin::Add, Bin::Xor, Bin::Or]);
                body.sum(&mut d, SUMS[1], op);
                maybe = std::mem::replace(&mut body.ops, ops);
                if twice {
                    maybe.extend(close.clone());
                } else {
                    maybe.push(Op::Jump(2));
                }
            } else {
                body.ops.push(Op::Jump(if twice { 3 } else { 2 }));
            }
            let out = |mark: u128| {
                let to = |i: usize| Lp { base: OUT, steps: [Step::Deref, Step::Off(i * 8)].into() };
                let mut v = vec![Op::Copy { d: to(0), s: Val::c(mark), n: 8 }];
                for (i, r) in [COUNTER, SUMS[0], SUMS[1], LAST].into_iter().enumerate() {
                    v.push(Op::Copy { d: to(i + 1), s: val(r), n: if matches!(r, COUNTER | LAST) { 8 } else { n } });
                }
                v.push(Op::Return);
                v
            };
            let blocks = vec![vec![Op::Jump(1)], body.ops, close.clone(), close, out(1), out(2), out(3), maybe];

            // The memory: numbers mostly small, so that the packets go on, and areas that sometimes overlap.
            let bits = d.of(&[3, 6, 16, 30]);
            let rare = d.of(&[10, 1000, 100_000]);
            let number = |d: &mut Dice| {
                let big = d.one_in(rare);
                let x = (d.up_to(1 << 30) as u64) << 34 | d.up_to(1 << 30) as u64;
                if big {
                    x
                } else {
                    let x = x % (1 << bits);
                    if t.kind == Kind::I && d.one_in(2) { x.wrapping_neg() } else { x }
                }
            };
            let area = if long { 20_000 * 8 } else { 450 * 8 };
            let mut memory = vec![0u8; 3 * area];
            for x in memory.chunks_mut(n) {
                let v = number(&mut d);
                x.copy_from_slice(&v.to_le_bytes()[..n]);
            }
            let places: [usize; 3] = match d.up_to(4) {
                0 => [0, 0, 0],
                1 => [0, area, n * d.up_to(40) as usize],
                _ => [0, area, 2 * area],
            };
            // A sum sometimes starts close to where it overflows.
            let edge = if t.kind == Kind::I { u64::MAX >> (65 - 8 * n) } else { u64::MAX };
            let first: Vec<u64> = (0..2)
                .map(|_| {
                    let x = number(&mut d);
                    if d.one_in(4) { edge.wrapping_sub(x.wrapping_mul(50)) } else { x }
                })
                .collect();
            let go = |run: &dyn Fn(&mut [u128])| {
                let mut memory = memory.clone();
                let mut out = [0u64; 5];
                let mut frame = [0u128; FRAME];
                let base = memory.as_mut_ptr() as usize;
                for (r, p) in PLACES.iter().zip(places) {
                    frame[*r as usize / 16] = (base + p) as u128;
                }
                frame[OUT as usize / 16] = out.as_mut_ptr() as u128;
                let at = |i: i64| if walk { base as i64 + i * n as i64 } else { i };
                frame[COUNTER as usize / 16] = at(start) as u128;
                frame[END as usize / 16] = at(end) as u128;
                for (r, v) in SUMS.iter().zip(&first) {
                    frame[*r as usize / 16] = *v as u128;
                }
                run(&mut frame);
                if walk {
                    out[1] = out[1].wrapping_sub(base as u64);
                    // Not written yet if the first turn panics.
                    out[4] = if out[4] == 0 { 0 } else { out[4].wrapping_sub(base as u64) };
                }
                (out, memory)
            };
            let want = go(&|frame| run(&blocks, frame));
            panics += (want.0[0] != 1) as u32;
            let locals = (0..FRAME as u32).map(|i| (i * 16, 16)).collect::<Vec<_>>();
            let busy = d.one_in(4);
            let got = go(&|frame| assert!(super::super::tests::go(blocks.clone(), locals.clone(), 0, frame, busy)));
            assert!(got == want, "round {round}, {t:?}: {:?}, {:?} expected\n{blocks:#?}", got.0, want.0);
        }
        let started = RUN.load(Relaxed) - before;
        assert!(started > 800 && panics > 300, "{started} {panics}");
    }
}
