//! Loops whose turns can be computed several at a time, on vectors: what one turn does, as a graph of values.
//!
//! Nothing is compiled here. `packets` turns the plan into machine code that runs before the loop, for as many turns as
//! it can prove ordinary; the loop itself stays as it is and does the rest. Whatever is not understood has no plan.
use std::collections::{BTreeMap, HashMap};

use crate::{
    codegen::{
        bytecode::*,
        opt::{Tracked, targets},
        values::{Kind, Num, arith, sext, trunc},
    },
    il::{Bin, Un},
};

/// Beyond this, a loop is too big to gain anything.
const MAX_BLOCKS: usize = 8;
const MAX_TURN: usize = 80;
/// Additions per turn in a checked sum, which bounds what a packet of turns can add.
pub(super) const MAX_PARTS: usize = 4;

/// Number of a node in the graph.
pub(super) type Id = usize;
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Node {
    /// Integer of this size.
    Const(u64, u8),
    /// What a register held when the turn began.
    Entry(u32, u8),
    /// Address of a place of the frame.
    Frame(u32),
    Load(Id, u8),
    /// A boolean if it is a comparison.
    Bin(Bin, Num, Id, Id),
    /// Whether this computation overflows.
    Over(Bin, Num, Id, Id),
    Widen(Num, u8, Id),
    Narrow(u8, Id),
    /// A boolean as an integer of this size.
    One(u8, Id),
    Pick(Id, Id, Id),
    True,
    Not(Id),
    Both(Id, Id),
}
use Node::*;

/// Register that accumulates a value at each turn.
pub(super) struct Sum {
    pub at: u32,
    pub n: u8,
    pub op: Bin,
    /// What is added, and when.
    pub parts: Vec<(Id, Id)>,
    /// The program panics if it overflows.
    pub checked: Option<Kind>,
}
pub(super) struct Store {
    pub to: Id,
    pub value: Id,
}
pub(super) struct Plan {
    pub nodes: Vec<Node>,
    /// Size of the lanes.
    pub lane: u8,
    /// Must hold, or not, at each turn: known in advance, from the first value and the step. The last one is tested first.
    pub bounds: Vec<(Id, bool)>,
    /// These numbers must not leave their type.
    pub limits: Vec<(Id, Kind)>,
    /// When the first holds, the second must be this.
    pub checks: Vec<(Id, Id, bool)>,
    pub stores: Vec<Store>,
    /// Each pair of accesses, address and size, that must not overlap.
    pub apart: Vec<((Id, u8), (Id, u8))>,
    pub sums: Vec<Sum>,
    /// Registers that grow by a constant at each turn.
    pub counters: Vec<(u32, u8, i64)>,
    /// Registers that hold a value of the previous turn.
    pub lasts: Vec<(u32, u8, Id)>,
    /// Nodes used as vectors: the same at each turn, growing by a constant, and read from memory.
    pub fixed: Vec<Id>,
    pub growing: Vec<(Id, i64)>,
    pub loads: Vec<Id>,
    steps: HashMap<Id, Option<i64>>,
}
impl Plan {
    pub fn step(&self, id: Id) -> i64 {
        self.steps.get(&id).copied().flatten().unwrap_or(0)
    }
    pub fn size(&self, id: Id) -> u8 {
        size(&self.nodes, id)
    }
    pub fn constant(&self, id: Id) -> Option<u64> {
        if let Const(c, _) = self.nodes[id] { Some(c) } else { None }
    }
    pub fn is_bool(&self, id: Id) -> bool {
        is_bool(&self.nodes, id)
    }
}
fn size(nodes: &[Node], id: Id) -> u8 {
    match nodes[id] {
        Const(_, n) | Entry(_, n) | Load(_, n) | Widen(_, n, _) | Narrow(n, _) | One(n, _) => n,
        Frame(_) => 8,
        Bin(op, t, ..) => {
            if op.is_cmp() {
                1
            } else {
                t.size
            }
        }
        Pick(_, a, _) => size(nodes, a),
        Over(..) | True | Not(_) | Both(..) => 1,
    }
}
fn is_bool(nodes: &[Node], id: Id) -> bool {
    match nodes[id] {
        Bin(op, ..) => op.is_cmp(),
        Over(..) | True | Not(_) | Both(..) => true,
        Pick(_, a, _) => is_bool(nodes, a),
        _ => false,
    }
}
/// Comparison of `b` and `a` that gives the same as `op` of `a` and `b`.
pub(super) fn mirror(op: Bin) -> Bin {
    match op {
        Bin::Lt => Bin::Gt,
        Bin::Le => Bin::Ge,
        Bin::Gt => Bin::Lt,
        Bin::Ge => Bin::Le,
        op => op,
    }
}
/// Smallest `k` such that `c` is at most 2 to the power of `k`.
pub(super) fn log_up(c: u64) -> u32 {
    c.checked_next_power_of_two().map_or(64, u64::trailing_zeros)
}

/// Registers written since the beginning of the turn: position and size, value.
type State = BTreeMap<(u32, u8), Id>;
struct Need {
    when: Id,
    cond: Id,
    want: bool,
    /// Leaves the loop, without a panic.
    exit: bool,
}
struct Turn<'a, 'db> {
    ir: &'a Ir<'db>,
    tr: &'a Tracked,
    nodes: Vec<Node>,
    needs: Vec<Need>,
    stores: Vec<Store>,
    /// Loads that come after something the program checks: too early before the loop.
    late: Vec<Id>,
    /// Value at the end of the turn of what it writes.
    end: State,
    limits: Vec<(Id, Kind)>,
    steps: HashMap<Id, Option<i64>>,
    lane: u8,
    fixed: Vec<Id>,
    growing: Vec<(Id, i64)>,
    loads: Vec<Id>,
    seen: Vec<Id>,
}

impl<'db> Ir<'db> {
    /// Blocks of the loop that starts with `head`, in the order of the program; only the innermost ones.
    pub(super) fn innermost(&mut self, head: u32, order: &[u32], rank: &[usize]) -> Option<Vec<u32>> {
        let mut inside = vec![head];
        let mut from: HashMap<u32, Vec<u32>> = HashMap::new();
        // A loop is a piece of the order, in which what comes back to the head is at the end.
        let first = rank[head as usize];
        let mut last = first;
        for (i, b) in order.iter().enumerate().skip(first) {
            if i > last + MAX_BLOCKS * 2 {
                break;
            }
            for op in &mut self.blocks[*b as usize] {
                targets(op, |t, _| {
                    from.entry(*t).or_default().push(*b);
                    if *t == head {
                        last = i;
                    }
                });
            }
        }
        let mut todo = from.get(&head)?.clone();
        while let Some(b) = todo.pop() {
            if !inside.contains(&b) {
                inside.push(b);
                todo.extend(from.get(&b)?);
            }
            if inside.len() > MAX_BLOCKS {
                return None;
            }
        }
        // Most loops stop here, before a look at the whole function.
        let fine = |op: &Op<'_>| {
            matches!(op, Op::Copy { .. } | Op::Addr { .. } | Op::Len { .. } | Op::Bin { .. } | Op::Checked { .. })
                || matches!(op, Op::Un { .. } | Op::Conv { .. } | Op::Assert { .. } | Op::Jump(_) | Op::Switch { .. })
        };
        let all = || inside.iter().flat_map(|b| &self.blocks[*b as usize]);
        if all().count() > MAX_TURN || !all().all(fine) {
            return None;
        }
        // Only one way in.
        for (i, b) in order.iter().enumerate() {
            if (first..=last).contains(&i) && inside.contains(b) {
                continue;
            }
            let mut other = false;
            for op in &mut self.blocks[*b as usize] {
                targets(op, |t, _| other |= *t != head && inside.contains(t));
            }
            if other {
                return None;
            }
        }
        if self.roots.iter().any(|r| r.1 != head && inside.contains(&r.1)) {
            return None;
        }
        inside.sort_by_key(|b| rank[*b as usize]);
        Some(inside)
    }
    /// `live`: registers alive when a turn begins.
    pub(super) fn plan(&self, inside: &[u32], tr: &Tracked, live: &[u64]) -> Option<Plan> {
        let mut t = Turn {
            ir: self,
            tr,
            nodes: vec![],
            needs: vec![],
            stores: vec![],
            late: vec![],
            end: State::new(),
            limits: vec![],
            steps: HashMap::new(),
            lane: 0,
            fixed: vec![],
            growing: vec![],
            loads: vec![],
            seen: vec![],
        };
        t.follow(inside)?;
        t.plan(live)
    }
}

/// What a turn does.
impl Turn<'_, '_> {
    fn add(&mut self, n: Node) -> Id {
        self.nodes.iter().position(|m| *m == n).unwrap_or_else(|| {
            self.nodes.push(n);
            self.nodes.len() - 1
        })
    }
    fn constant(&mut self, c: u128, n: u8) -> Id {
        self.add(Const(trunc(c, n) as u64, n))
    }
    fn known(&self, id: Id) -> Option<u64> {
        if let Const(c, _) = self.nodes[id] { Some(c) } else { None }
    }
    fn is_bool(&self, id: Id) -> bool {
        is_bool(&self.nodes, id)
    }
    fn size(&self, id: Id) -> u8 {
        size(&self.nodes, id)
    }
    fn not(&mut self, id: Id) -> Id {
        if let Not(a) = self.nodes[id] { a } else { self.add(Not(id)) }
    }
    fn both(&mut self, a: Id, b: Id) -> Id {
        match (self.nodes[a], self.nodes[b]) {
            (True, _) => b,
            (_, True) => a,
            _ => self.add(Both(a, b)),
        }
    }
    fn boolean(&mut self, id: Id) -> Id {
        if self.is_bool(id) {
            return id;
        }
        match self.known(id) {
            Some(c) => {
                let yes = self.add(True);
                if c != 0 { yes } else { self.not(yes) }
            }
            None => {
                let zero = self.constant(0, self.size(id));
                let same = self.add(Bin(Bin::Eq, Num { kind: Kind::U, size: self.size(id) }, id, zero));
                self.not(same)
            }
        }
    }
    fn integer(&mut self, id: Id, n: u8) -> Id {
        if self.is_bool(id) { self.add(One(n, id)) } else { id }
    }
    fn bin(&mut self, op: Bin, t: Num, a: Id, b: Id) -> Option<Id> {
        use crate::il::Bin::*;
        if self.is_bool(a) || self.is_bool(b) {
            let (a, b) = (self.boolean(a), self.boolean(b));
            let (na, nb) = (self.not(a), self.not(b));
            let fixed = |s: &Self, x: Id| match s.nodes[x] {
                True => Some(true),
                Not(y) if s.nodes[y] == True => Some(false),
                _ => None,
            };
            return Some(match (op, fixed(self, b)) {
                (And, _) => self.both(a, b),
                (Or, _) => {
                    let none = self.both(na, nb);
                    self.not(none)
                }
                (Xor | Ne, Some(true)) | (Eq, Some(false)) => na,
                (Xor | Ne, Some(false)) | (Eq, Some(true)) => a,
                _ => return None,
            });
        }
        if t.kind == Kind::F {
            return (!op.is_cmp()).then(|| self.add(Bin(op, t, a, b)));
        }
        if let (Some(x), Some(y)) = (self.known(a), self.known(b)) {
            let r = arith(op, t, x as u128, y as u128, t).0;
            return Some(if op.is_cmp() {
                let yes = self.add(True);
                if r != 0 { yes } else { self.not(yes) }
            } else {
                self.constant(r, t.size)
            });
        }
        let (mut op, mut a, mut b) = (op, a, b);
        if self.known(a).is_some() && (op.is_cmp() || matches!(op, Add | Mul | And | Or | Xor)) {
            (a, b) = (b, a);
            op = mirror(op);
        }
        // The sign does not change these: one form for both.
        let t =
            if matches!(op, Add | Sub | Mul | And | Or | Xor | Shl | Eq | Ne) { Num { kind: Kind::U, ..t } } else { t };
        if let Some(c) = self.known(b) {
            let c = match op {
                Sub => {
                    op = Add;
                    (c as u128).wrapping_neg()
                }
                _ => c as u128,
            };
            b = self.constant(c, t.size);
            if op == Add {
                if let Bin(Add, u, x, y) = self.nodes[a]
                    && u == t
                    && let Some(d) = self.known(y)
                {
                    a = x;
                    b = self.constant(c.wrapping_add(d as u128), t.size);
                }
                if self.known(b) == Some(0) {
                    return Some(a);
                }
            }
        }
        Some(self.add(Bin(op, t, a, b)))
    }
    fn read(&mut self, st: &State, at: u32, n: u8) -> Option<Id> {
        if let Some(v) = st.get(&(at, n)) {
            return Some(*v);
        }
        let apart = st.keys().all(|(o, m)| o + *m as u32 <= at || at + n as u32 <= *o);
        apart.then(|| self.add(Entry(at, n)))
    }
    fn write(&mut self, st: &mut State, at: u32, n: u8, v: Id) -> Option<()> {
        st.remove(&(at, n));
        if st.keys().any(|(o, m)| at < o + *m as u32 && *o < at + n as u32) {
            return None;
        }
        st.insert((at, n), v);
        Some(())
    }
    /// Address of a place, and the length that goes with it.
    fn address(&mut self, st: &State, p: &Lp) -> Option<(Id, Option<Id>)> {
        let word = Num { kind: Kind::U, size: 8 };
        let (mut a, mut meta) = (None, None);
        for s in p.steps.iter() {
            let here = a;
            a = Some(match *s {
                Step::Deref => match here {
                    None => self.read(st, p.base, 8)?,
                    Some(a) => self.load(a, 8)?,
                },
                Step::DerefFat => match here {
                    None => {
                        meta = Some(self.read(st, p.base + 8, 8)?);
                        self.read(st, p.base, 8)?
                    }
                    Some(a) => {
                        let eight = self.constant(8, 8);
                        let next = self.bin(Bin::Add, word, a, eight)?;
                        meta = Some(self.load(next, 8)?);
                        self.load(a, 8)?
                    }
                },
                Step::Off(o) => {
                    let (a, o) = (here.unwrap_or_else(|| self.add(Frame(p.base))), self.constant(o as u128, 8));
                    self.bin(Bin::Add, word, a, o)?
                }
                Step::Index { local, stride } => {
                    let a = here.unwrap_or_else(|| self.add(Frame(p.base)));
                    let (i, k) = (self.read(st, local, 8)?, self.constant(stride as u128, 8));
                    let i = if stride == 1 { i } else { self.bin(Bin::Mul, word, i, k)? };
                    self.bin(Bin::Add, word, a, i)?
                }
                _ => return None,
            });
        }
        Some((a.unwrap_or_else(|| self.add(Frame(p.base))), meta))
    }
    fn load(&mut self, a: Id, n: u8) -> Option<Id> {
        if let Some(s) = self.stores.iter().find(|s| s.to == a) {
            return (self.size(s.value) == n).then_some(s.value);
        }
        let known = self.nodes.len();
        let id = self.add(Load(a, n));
        if id == known && !self.needs.is_empty() {
            self.late.push(id);
        }
        Some(id)
    }
    fn is_register(&self, p: &Lp) -> bool {
        p.steps.is_empty() && self.ir.is_tracked(self.tr, p.base)
    }
    /// The `n` bytes at `o` of this value.
    fn value(&mut self, st: &State, v: &Val, o: u32, n: u8) -> Option<Id> {
        if !matches!(n, 1 | 2 | 4 | 8) {
            return None;
        }
        match v {
            Val::C(c) => Some(self.constant(c.get() >> (o * 8), n)),
            Val::P(p) if self.is_register(p) => self.read(st, p.base + o, n),
            v => {
                let a = match v {
                    Val::P(p) => self.address(st, p)?.0,
                    Val::M(p) => self.constant(*p as u128, 8),
                    Val::C(_) => unreachable!(),
                };
                let o = self.constant(o as u128, 8);
                let a = self.bin(Bin::Add, Num { kind: Kind::U, size: 8 }, a, o)?;
                self.load(a, n)
            }
        }
    }
    fn set(&mut self, st: &mut State, d: &Lp, n: u8, v: Id) -> Option<()> {
        if self.is_register(d) {
            return self.write(st, d.base, n, v);
        }
        let (to, value) = (self.address(st, d)?.0, self.integer(v, n));
        if let Some(s) = self.stores.iter_mut().find(|s| s.to == to) {
            if size(&self.nodes, s.value) != n {
                return None;
            }
            s.value = value;
        } else {
            self.stores.push(Store { to, value });
        }
        Some(())
    }
    /// One instruction; `when`: what makes the turn go through it.
    fn op(&mut self, st: &mut State, when: Id, op: &Op<'_>) -> Option<()> {
        match op {
            Op::Copy { d, s, n } => {
                let n = if let Val::C(_) = s { (*n).min(16) } else { *n };
                if matches!(n, 1 | 2 | 4 | 8) {
                    let v = self.value(st, s, 0, n as u8)?;
                    return self.set(st, d, n as u8, v);
                }
                if !self.is_register(d) || n % 8 != 0 || n > 64 {
                    return None;
                }
                let parts: Option<Vec<Id>> = (0..n as u32).step_by(8).map(|o| self.value(st, s, o, 8)).collect();
                for (i, v) in parts?.into_iter().enumerate() {
                    self.write(st, d.base + 8 * i as u32, 8, v)?;
                }
            }
            Op::Addr { d, p, fat } => {
                if !self.is_register(d) {
                    return None;
                }
                let (a, meta) = self.address(st, p)?;
                self.write(st, d.base, 8, a)?;
                if *fat {
                    let meta = meta.unwrap_or_else(|| self.constant(0, 8));
                    self.write(st, d.base + 8, 8, meta)?;
                }
            }
            Op::Len { d, p, fixed } => {
                let n = match fixed {
                    Some(n) => self.constant(*n as u128, 8),
                    None => self.address(st, p)?.1?,
                };
                self.set(st, d, 8, n)?;
            }
            Op::Bin { op, t, u, d, a, b } => {
                let (a, b) = self.operands(st, *op, *t, *u, a, b)?;
                let r = self.bin(*op, *t, a, b)?;
                self.set(st, d, if op.is_cmp() { 1 } else { t.size }, r)?;
            }
            Op::Checked { op, t, u, d, f, a, b } => {
                let (a, b) = self.operands(st, *op, *t, *u, a, b)?;
                let r = self.bin(*op, *t, a, b)?;
                let o = match (op, self.known(a), self.known(b)) {
                    (_, Some(x), Some(y)) => Some(arith(*op, *t, x as u128, y as u128, *t).1),
                    (Bin::Shl | Bin::Shr | Bin::And | Bin::Or | Bin::Xor, ..) => Some(false),
                    _ => None,
                };
                let o = match o {
                    Some(o) => {
                        let yes = self.add(True);
                        if o { yes } else { self.not(yes) }
                    }
                    None if t.kind == Kind::F || self.is_bool(a) || self.is_bool(b) => return None,
                    None => {
                        let swap = self.known(a).is_some() && matches!(op, Bin::Add | Bin::Mul);
                        let (a, b) = if swap { (b, a) } else { (a, b) };
                        self.add(Over(*op, *t, a, b))
                    }
                };
                self.set(st, d, t.size, r)?;
                self.set(st, f, 1, o)?;
            }
            Op::Un { op, t, d, a } => {
                let n = t.size.max(1);
                let x = self.value(st, a, 0, n)?;
                let u = Num { kind: Kind::U, size: n };
                let r = if self.is_bool(x) || t.size == 0 {
                    let x = self.boolean(x);
                    if t.size != 0 {
                        return None;
                    }
                    self.not(x)
                } else {
                    let c = |s: &mut Self, c| s.constant(c, n);
                    match (op, t.kind) {
                        (Un::Not, _) => {
                            let ones = c(self, u128::MAX);
                            self.bin(Bin::Xor, u, x, ones)?
                        }
                        (Un::Neg, Kind::F) => {
                            let sign = c(self, 1 << (n as u32 * 8 - 1));
                            self.bin(Bin::Xor, u, x, sign)?
                        }
                        _ => {
                            let zero = c(self, 0);
                            self.bin(Bin::Sub, u, zero, x)?
                        }
                    }
                };
                self.set(st, d, n, r)?;
            }
            Op::Conv { from, to, d, a } => {
                if [from, to].iter().any(|t| matches!(t.kind, Kind::F | Kind::Fat)) {
                    return None;
                }
                let x = self.value(st, a, 0, from.size)?;
                let r = if self.is_bool(x) {
                    self.add(One(to.size, x))
                } else if let Some(c) = self.known(x) {
                    let c = if from.kind == Kind::I { sext(c as u128, from.size) as u128 } else { c as u128 };
                    self.constant(c, to.size)
                } else if from.size == to.size {
                    x
                } else if from.size < to.size {
                    self.add(Widen(*from, to.size, x))
                } else {
                    self.add(Narrow(to.size, x))
                };
                self.set(st, d, to.size, r)?;
            }
            Op::Assert { a, expected, .. } => {
                let a = self.value(st, a, 0, 1)?;
                let cond = self.boolean(a);
                self.needs.push(Need { when, cond, want: *expected, exit: false });
            }
            _ => return None,
        }
        Some(())
    }
    fn operands(&mut self, st: &State, op: Bin, t: Num, u: Num, a: &Val, b: &Val) -> Option<(Id, Id)> {
        if t.kind == Kind::Fat {
            return None;
        }
        let a = self.value(st, a, 0, t.size)?;
        if matches!(op, Bin::Shl | Bin::Shr) {
            // Only by a constant, which then takes the size of the number.
            let Val::C(c) = b else { return None };
            let by = trunc(c.get(), u.size);
            return (by < t.size as u128 * 8).then(|| (a, self.constant(by, t.size)));
        }
        Some((a, self.value(st, b, 0, t.size)?))
    }
    fn follow(&mut self, inside: &[u32]) -> Option<()> {
        let yes = self.add(True);
        // What arrives at each block: when, and with which registers.
        let mut ways: HashMap<u32, Vec<(Id, State)>> = HashMap::from([(inside[0], vec![(yes, State::new())])]);
        let mut back = vec![];
        for (i, b) in inside.iter().enumerate() {
            let (when, mut st) = self.join(ways.remove(b)?)?;
            let (last, ops) = self.ir.blocks[*b as usize].split_last()?;
            let (known, written) = (self.nodes.len(), self.stores.len());
            for op in ops {
                self.op(&mut st, when, op)?;
            }
            // Nothing says that the other turns may read or write here.
            if when != yes
                && (self.stores.len() != written || self.nodes[known..].iter().any(|n| matches!(n, Load(..))))
            {
                return None;
            }
            let mut go = |to: u32, when: Id| {
                if to == inside[0] {
                    back.push((when, st.clone()));
                } else if inside[i + 1..].contains(&to) {
                    ways.entry(to).or_default().push((when, st.clone()));
                } else {
                    return false;
                }
                true
            };
            match last {
                Op::Jump(t) => {
                    if !go(*t, when) {
                        return None;
                    }
                }
                Op::Switch { a, t, cases, other } if cases.len() == 1 => {
                    let ((c, yes), no) = (cases[0], *other);
                    let known = self.nodes.len();
                    let x = self.value(&st, a, 0, t.size)?;
                    let cond = if self.is_bool(x) {
                        match c {
                            0 => self.not(x),
                            1 => x,
                            _ => return None,
                        }
                    } else {
                        let c = self.constant(c, t.size);
                        self.bin(Bin::Eq, Num { kind: Kind::U, size: t.size }, x, c)?
                    };
                    if self.nodes[known..].iter().any(|n| matches!(n, Load(..))) {
                        return None;
                    }
                    let other = self.not(cond);
                    let here = |t: u32| inside.contains(&t);
                    match (here(yes), here(no)) {
                        (true, true) => {
                            let (x, y) = (self.both(when, cond), self.both(when, other));
                            if !go(yes, x) || !go(no, y) {
                                return None;
                            }
                        }
                        (a, b) if a != b => {
                            self.needs.push(Need { when, cond, want: a, exit: true });
                            if !go(if a { yes } else { no }, when) {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        let (when, st) = self.join(back)?;
        self.end = st;
        (when == yes).then_some(())
    }
    /// Several ways to the same place, by pairs that differ only by the last choice.
    fn join(&mut self, mut ways: Vec<(Id, State)>) -> Option<(Id, State)> {
        while ways.len() > 1 {
            let (i, j, c, when) = (0..ways.len()).find_map(|i| {
                (i + 1..ways.len()).find_map(|j| {
                    let (when, c) = self.split(ways[i].0, ways[j].0)?;
                    Some((i, j, c, when))
                })
            })?;
            let y = ways.remove(j).1;
            let x = ways.remove(i).1;
            let mut st = State::new();
            for (at, n) in x.keys().chain(y.keys()).copied().collect::<std::collections::BTreeSet<_>>() {
                let (mut a, mut b) = (self.read(&x, at, n)?, self.read(&y, at, n)?);
                if a != b {
                    if self.is_bool(a) != self.is_bool(b) {
                        (a, b) = (self.integer(a, n), self.integer(b, n));
                    }
                    a = self.add(Pick(c, a, b));
                }
                self.write(&mut st, at, n, a)?;
            }
            ways.push((when, st));
        }
        ways.pop()
    }
    /// What two conditions have in common, and the choice that separates them, true for the first one.
    fn split(&self, x: Id, y: Id) -> Option<(Id, Id)> {
        let yes = self.nodes.iter().position(|n| *n == True)?;
        let opposite = |a: Id, b: Id| self.nodes[a] == Not(b) || self.nodes[b] == Not(a);
        if opposite(x, y) {
            return Some((yes, x));
        }
        match (self.nodes[x], self.nodes[y]) {
            (Both(p, a), Both(q, b)) if p == q && opposite(a, b) => Some((p, a)),
            _ => None,
        }
    }
}

/// What can be done with it.
impl Turn<'_, '_> {
    /// By how much a number grows at each turn, in its type; 0 if it does not change.
    fn step(&mut self, id: Id) -> Option<i64> {
        if let Some(s) = self.steps.get(&id) {
            return *s;
        }
        let s = self.step_of(id).filter(|s| s.unsigned_abs() < 1 << 31);
        self.steps.insert(id, s);
        s
    }
    fn step_of(&mut self, id: Id) -> Option<i64> {
        let none = |s: Option<i64>| s.filter(|s| *s == 0);
        match self.nodes[id] {
            Const(..) | Frame(_) | True => Some(0),
            Entry(at, n) => match self.end.get(&(at, n)) {
                None => Some(0),
                Some(e) if *e == id => Some(0),
                Some(e) => match self.nodes[*e] {
                    Bin(Bin::Add, _, a, c) if a == id => self.known(c).map(|c| sext(c as u128, n) as i64),
                    _ => None,
                },
            },
            Load(a, _) | Not(a) | One(_, a) => none(self.step(a)),
            Bin(op, t, a, b) => {
                let c = self.known(b);
                // A division must wait until the program has checked it.
                if matches!(op, Bin::Div | Bin::Rem) && (c.is_none_or(|c| c == 0) || t.kind != Kind::U) {
                    return None;
                }
                let (x, y) = (self.step(a)?, self.step(b)?);
                if (x, y) == (0, 0) {
                    return Some(0);
                }
                match op {
                    _ if t.kind == Kind::F => None,
                    Bin::Add => x.checked_add(y),
                    Bin::Sub => x.checked_sub(y),
                    Bin::Mul => x.checked_mul(sext(c? as u128, t.size) as i64),
                    Bin::Shl => x.checked_mul(1i64.checked_shl(c? as u32).filter(|k| *k > 0)?),
                    _ => None,
                }
            }
            Widen(from, _, a) => {
                let s = self.step(a)?;
                if s != 0 && !self.limits.contains(&(a, from.kind)) {
                    self.limits.push((a, from.kind));
                }
                Some(s)
            }
            Narrow(_, a) => self.step(a),
            Over(_, _, a, b) | Both(a, b) => none(self.step(a)).and(none(self.step(b))),
            Pick(c, a, b) => none(self.step(c)).and(none(self.step(a))).and(none(self.step(b))),
        }
    }
    /// Can all this be computed before the loop?
    fn is_early(&self, id: Id) -> bool {
        match self.nodes[id] {
            Const(..) | Entry(..) | Frame(_) | True => true,
            Load(a, _) => !self.late.contains(&id) && self.is_early(a),
            Widen(_, _, a) | Narrow(_, a) | One(_, a) | Not(a) => self.is_early(a),
            Bin(_, _, a, b) | Over(_, _, a, b) | Both(a, b) => self.is_early(a) && self.is_early(b),
            Pick(c, a, b) => self.is_early(c) && self.is_early(a) && self.is_early(b),
        }
    }
    /// Is the number of turns during which this holds known in advance?
    fn is_bounded(&mut self, id: Id, want: bool) -> bool {
        if !self.is_early(id) {
            return false;
        }
        if self.step(id) == Some(0) {
            return true;
        }
        match self.nodes[id] {
            Not(a) => self.is_bounded(a, !want),
            Bin(op, t, a, b) if op.is_cmp() && t.kind != Kind::F => {
                // Equality holds once at most.
                let once = op == if want { Bin::Eq } else { Bin::Ne };
                let (x, y) = (self.step(a), self.step(b));
                !once && matches!((x, y), (Some(0), Some(_)) | (Some(_), Some(0)))
            }
            Over(op, _, a, b) if !want => {
                // The result grows too.
                let c = self.known(b);
                self.step(a).is_some()
                    && self.step(b).is_some()
                    && (matches!(op, Bin::Add | Bin::Sub) || op == Bin::Mul && c.is_some_and(|c| c < 1 << 31))
            }
            _ => false,
        }
    }
    fn lanes_of(&mut self, n: u8) -> Option<()> {
        if self.lane == 0 {
            self.lane = n;
        }
        (self.lane == n).then_some(())
    }
    /// Checks that this can be a vector: a mask if it is a boolean.
    fn vector(&mut self, id: Id) -> Option<()> {
        if self.seen.contains(&id) {
            return Some(());
        }
        match self.step(id) {
            Some(0) => {
                if !self.is_bool(id) {
                    self.lanes_of(self.size(id))?;
                }
                self.fixed.push(id);
            }
            Some(s) => {
                self.lanes_of(self.size(id))?;
                self.growing.push((id, s));
            }
            None => match self.nodes[id] {
                Load(a, n) => {
                    if self.step(a) != Some(n as i64) {
                        return None;
                    }
                    self.lanes_of(n)?;
                    self.loads.push(id);
                }
                Bin(op, t, a, b) => {
                    self.lanes_of(t.size)?;
                    let c = self.known(b);
                    let fine = match op {
                        _ if t.kind == Kind::F => {
                            t.size >= 4 && matches!(op, Bin::Add | Bin::Sub | Bin::Mul | Bin::Div)
                        }
                        Bin::Mul => t.size > 1,
                        Bin::Shl | Bin::Shr => t.size > 1 && c.is_some(),
                        Bin::Div | Bin::Rem => {
                            t.size > 1
                                && c.is_some_and(|c| {
                                    c.is_power_of_two() && (t.kind == Kind::U || log_up(c) < t.size as u32 * 8 - 1)
                                })
                        }
                        _ => true,
                    };
                    if !fine {
                        return None;
                    }
                    self.vector(a)?;
                    self.vector(b)?;
                }
                One(n, a) => {
                    self.lanes_of(n)?;
                    self.vector(a)?;
                }
                Pick(c, a, b) => {
                    self.vector(c)?;
                    self.vector(a)?;
                    self.vector(b)?;
                }
                Not(a) => self.vector(a)?,
                Both(a, b) => {
                    self.vector(a)?;
                    self.vector(b)?;
                }
                Entry(..) | Const(..) | Frame(_) | True | Over(..) | Widen(..) | Narrow(..) => return None,
            },
        }
        self.seen.push(id);
        Some(())
    }
    /// Is `id` the register `from` followed by additions? Notes what is added, and the intermediate results.
    fn sum(&mut self, id: Id, from: Id, when: Id, op: &mut Option<Bin>, out: &mut Sum, links: &mut Vec<Id>) -> bool {
        if id == from {
            return true;
        }
        links.push(id);
        match self.nodes[id] {
            Bin(o @ (Bin::Add | Bin::Xor | Bin::Or | Bin::And), t, a, b) if t.kind != Kind::F => {
                if *op.get_or_insert(o) != o {
                    return false;
                }
                let known = (out.parts.len(), links.len());
                for (a, b) in [(a, b), (b, a)] {
                    if self.sum(a, from, when, op, out, links) {
                        out.parts.push((when, b));
                        return true;
                    }
                    out.parts.truncate(known.0);
                    links.truncate(known.1);
                }
                false
            }
            Pick(c, a, b) => {
                let other = self.not(c);
                let (x, y) = (self.both(when, c), self.both(when, other));
                self.sum(a, from, x, op, out, links) && self.sum(b, from, y, op, out, links)
            }
            _ => false,
        }
    }
    fn plan(mut self, live: &[u64]) -> Option<Plan> {
        // A register read by pieces, or whole after a piece was written.
        for node in &self.nodes {
            if let Entry(at, n) = node {
                let hit = |(o, m): &(u32, u8)| *at < o + *m as u32 && *o < at + *n as u32;
                if self.end.keys().any(|k| hit(k) && k != &(*at, *n)) {
                    return None;
                }
            }
        }
        let yes = self.add(True);
        let (mut sums, mut counters, mut lasts) = (vec![], vec![], vec![]);
        let mut links = vec![];
        for ((at, n), end) in self.end.clone() {
            if !self.ir.any_live(self.tr, live, at, n as u32) {
                continue;
            }
            let from = self.add(Entry(at, n));
            if end == from {
                continue;
            }
            if let Some(s) = self.step(from) {
                counters.push((at, n, s));
                continue;
            }
            if !self.is_bool(end) && self.step(end).is_some() {
                lasts.push((at, n, end));
                continue;
            }
            let mut s = Sum { at, n, op: Bin::Add, parts: vec![], checked: None };
            let (mut op, mut mine) = (None, vec![]);
            if !self.sum(end, from, yes, &mut op, &mut s, &mut mine) {
                return None;
            }
            s.op = op?;
            links.push(mine);
            sums.push(s);
        }
        let (mut bounds, mut checks) = (vec![], vec![]);
        for Need { when, cond, want, exit } in std::mem::take(&mut self.needs) {
            if self.is_bounded(cond, want) {
                if !bounds.contains(&(cond, want)) {
                    bounds.push((cond, want));
                }
                continue;
            }
            if exit {
                return None;
            }
            if let Over(op, t, a, b) = self.nodes[cond]
                && !want
            {
                let r = self.bin(op, t, a, b)?;
                if let Some(i) = links.iter().position(|l| l.contains(&r)) {
                    if op != Bin::Add || t.size < 4 || sums[i].parts.len() > MAX_PARTS {
                        return None;
                    }
                    sums[i].checked = Some(t.kind);
                    continue;
                }
                self.vector(a)?;
                self.vector(b)?;
                self.lanes_of(t.size)?;
                let small = self.known(b).is_some_and(|c| c > 0 && log_up(c) < t.size as u32 * 8 - 1);
                if op == Bin::Mul && !small {
                    return None;
                }
            } else {
                self.vector(cond)?;
            }
            self.vector(when)?;
            checks.push((when, cond, want));
        }
        for s in &sums {
            self.lanes_of(s.n)?;
            for (when, v) in &s.parts {
                if self.is_bool(*v) || s.op == Bin::And && *when != yes {
                    return None;
                }
                self.vector(*when)?;
                self.vector(*v)?;
            }
        }
        // After an overflow, the turns are done again: it must not be noticed.
        if sums.iter().any(|s| s.checked.is_some()) && !self.stores.is_empty() || bounds.is_empty() {
            return None;
        }
        let stores = std::mem::take(&mut self.stores);
        let mut apart = vec![];
        for (i, s) in stores.iter().enumerate() {
            let n = self.size(s.value);
            if self.step(s.to) != Some(n as i64) {
                return None;
            }
            self.vector(s.value)?;
            apart.extend(stores[..i].iter().map(|o| ((s.to, n), (o.to, size(&self.nodes, o.value)))));
            for node in self.nodes.clone() {
                if let Load(a, m) = node
                    && (a, m) != (s.to, n)
                {
                    self.step(a)?;
                    apart.push(((s.to, n), (a, m)));
                }
            }
        }
        if sums.is_empty() && stores.is_empty() || self.limits.iter().any(|l| !self.is_early(l.0)) {
            return None;
        }
        Some(Plan {
            nodes: self.nodes,
            lane: self.lane,
            bounds,
            limits: self.limits,
            checks,
            stores,
            apart,
            sums,
            counters,
            lasts,
            fixed: self.fixed,
            growing: self.growing,
            loads: self.loads,
            steps: self.steps,
        })
    }
}
