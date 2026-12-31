//! Vectors of 16 bytes: the registers that hold them, and the operations done without leaving the machine code.
use std::collections::BTreeSet;

use cranelift_codegen::ir::{Endianness, InstBuilder, MemFlagsData, Type, Value, condcodes::IntCC, types::*};

use super::{Gen, int};
use crate::{
    codegen::{
        bytecode::*,
        opt::{A, accesses},
        values::{Kind, Num},
    },
    il::Bin,
};

/// Vector of 16 bytes made of these lanes.
fn lanes(t: Type) -> Type {
    t.by(128 / t.bits()).expect("lanes of a vector")
}

impl Ir<'_> {
    /// Registers of 16 bytes used as vectors: by an operation, or copied from or to one of them.
    pub(super) fn vectors(&mut self) -> BTreeSet<u32> {
        let mut found = BTreeSet::new();
        let mut copies = vec![];
        for op in self.blocks.iter_mut().flatten() {
            match op {
                Op::Native { direct: Some(Direct::Simd(..)), .. } => {
                    for a in accesses(op) {
                        if let A::Read(Val::P(p), 16) | A::Write(p, 16) = a
                            && p.steps.is_empty()
                        {
                            found.insert(p.base);
                        }
                    }
                }
                Op::Copy { d, s: Val::P(s), n: 16 } if d.steps.is_empty() && s.steps.is_empty() => {
                    copies.push((d.base, s.base));
                }
                _ => {}
            }
        }
        let mut before = 0;
        while found.len() != before {
            before = found.len();
            for (d, s) in &copies {
                if found.contains(d) || found.contains(s) {
                    found.extend([*d, *s]);
                }
            }
        }
        found
    }
}

impl<'db> Gen<'_, 'db> {
    /// The same 16 bytes, seen as other lanes.
    fn view(&mut self, x: Value, t: Type) -> Value {
        if self.b.func.dfg.value_type(x) == t {
            x
        } else {
            self.b.ins().bitcast(t, MemFlagsData::new().with_endianness(Endianness::Little), x)
        }
    }
    /// Variable of 16 bytes that contains `n` aligned bytes at `at`, and their lane.
    fn around(&self, at: u32, n: u32) -> Option<(u32, Type, u8)> {
        let t = int(n as usize)?;
        let (o, (m, _)) = self.vars.range(at.saturating_sub(15)..=at).next_back()?;
        (*m == 16 && at - o < 16 && (at - o).is_multiple_of(n)).then(|| (*o, lanes(t), ((at - o) / n) as u8))
    }
    /// Does a variable hold each half of these 16 bytes?
    fn halves(&self, at: u32, n: u32) -> bool {
        n == 16 && [at, at + 8].iter().all(|o| self.vars.get(o).is_some_and(|v| v.0 == 8))
    }
    /// Reads a lane of a vector, or a vector from its two halves, without going through the memory: the processor
    /// would wait for the end of the writes.
    pub(super) fn get_part(&mut self, at: u32, n: u32) -> Option<Value> {
        if self.halves(at, n) {
            let (lo, hi) = (self.get(at, 8), self.get(at + 8, 8));
            let v = self.b.ins().scalar_to_vector(I64X2, lo);
            let v = self.b.ins().insertlane(v, hi, 1);
            return Some(self.view(v, I8X16));
        }
        let (o, t, i) = self.around(at, n)?;
        let v = self.get(o, 16);
        let v = self.view(v, t);
        Some(self.b.ins().extractlane(v, i))
    }
    /// The opposite; false if there is nothing of the kind here.
    pub(super) fn set_part(&mut self, at: u32, n: u32, x: Value) -> bool {
        if self.halves(at, n) {
            let v = self.view(x, I64X2);
            for i in 0..2 {
                let x = self.b.ins().extractlane(v, i);
                self.set(at + i as u32 * 8, 8, x);
            }
            return true;
        }
        let Some((o, t, i)) = self.around(at, n) else { return false };
        let v = self.get(o, 16);
        let v = self.view(v, t);
        let v = self.b.ins().insertlane(v, x, i);
        let v = self.view(v, I8X16);
        self.set(o, 16, v);
        true
    }

    /// False, before any instruction: the operation is left to the helper function.
    pub(super) fn simd(&mut self, op: Simd, t: Num, args: &[Val], sizes: &[u32], d: &Lp, ret: usize) -> bool {
        let Some(lane) = int(t.size as usize) else { return false };
        let (ty, n) = (lanes(lane), 16 / t.size as usize);
        // Number of a lane: only a constant.
        let index = |k: usize| match args.get(k) {
            Some(Val::C(c)) if sizes[k] == 4 && (c.get() as u32 as usize) < n => Some(c.get() as u8),
            _ => None,
        };
        let r = match op {
            Simd::Splat if ret == 16 => {
                let x = self.val(&args[0], t.size as u32);
                self.b.ins().splat(ty, x)
            }
            Simd::Bin(op) if ret == 16 && sizes[..2] == [16, 16] => {
                let (x, y) = (self.vector(&args[0], ty), self.vector(&args[1], ty));
                self.lanewise(op, t, x, y)
            }
            Simd::Saturating(op) if ret == 16 => {
                let (x, y) = (self.vector(&args[0], ty), self.vector(&args[1], ty));
                match (op, t.kind) {
                    (Bin::Add, Kind::I) => self.b.ins().sadd_sat(x, y),
                    (Bin::Add, _) => self.b.ins().uadd_sat(x, y),
                    (_, Kind::I) => self.b.ins().ssub_sat(x, y),
                    _ => self.b.ins().usub_sat(x, y),
                }
            }
            Simd::Neg if ret == 16 => {
                if t.kind == Kind::F {
                    let x = self.vector(&args[0], floats(t));
                    self.b.ins().fneg(x)
                } else {
                    let x = self.vector(&args[0], ty);
                    self.b.ins().ineg(x)
                }
            }
            Simd::Bitmask => {
                let Some(out) = int(ret) else { return false };
                let x = self.vector(&args[0], ty);
                let bits = self.b.ins().vhigh_bits(I32, x);
                self.fit(bits, out)
            }
            Simd::Select if ret == 16 => {
                let c = self.vector(&args[0], I8X16);
                let (x, y) = (self.vector(&args[1], I8X16), self.vector(&args[2], I8X16));
                self.b.ins().bitselect(c, x, y)
            }
            Simd::Shuffle if ret == 16 && sizes[2] as usize == 4 * n => {
                let from: Option<Vec<usize>> = (0..n)
                    .map(|i| match &args[2] {
                        Val::C(c) if n <= 4 => Some((c.get() >> (32 * i)) as u32 as usize),
                        // A constant: its bytes never change.
                        Val::M(p) => Some(unsafe { (*p as *const u32).add(i).read_unaligned() } as usize),
                        _ => None,
                    })
                    .map(|k| k.filter(|k| *k < 2 * n))
                    .collect();
                let Some(from) = from else { return false };
                let size = t.size as usize;
                let mask: Vec<u8> = from.iter().flat_map(|k| (0..size).map(move |j| (k * size + j) as u8)).collect();
                let (x, y) = (self.vector(&args[0], I8X16), self.vector(&args[1], I8X16));
                let mask = self.b.func.dfg.immediates.push(mask.into());
                self.b.ins().shuffle(x, y, mask)
            }
            Simd::Extract if ret == t.size as usize => {
                let Some(i) = index(1) else { return false };
                let x = self.vector(&args[0], ty);
                self.b.ins().extractlane(x, i)
            }
            Simd::Insert if ret == 16 && sizes[2] == t.size as u32 => {
                let Some(i) = index(1) else { return false };
                let (x, y) = (self.vector(&args[0], ty), self.val(&args[2], t.size as u32));
                self.b.ins().insertlane(x, y, i)
            }
            Simd::Any | Simd::All if ret == 1 => {
                let x = self.vector(&args[0], ty);
                if let Simd::Any = op { self.b.ins().vany_true(x) } else { self.b.ins().vall_true(x) }
            }
            Simd::Same if ret == 16 => self.vector(&args[0], I8X16),
            _ => return false,
        };
        if ret == 16 {
            let r = self.view(r, I8X16);
            self.write(d, 16, r);
        } else {
            self.write(d, ret as u32, r);
        }
        true
    }
    fn vector(&mut self, v: &Val, t: Type) -> Value {
        let x = self.val(v, 16);
        self.view(x, t)
    }
    /// Only the operations and the lanes that `simd::direct` accepts.
    fn lanewise(&mut self, op: Bin, t: Num, x: Value, y: Value) -> Value {
        if t.kind == Kind::F {
            let (x, y) = (self.view(x, floats(t)), self.view(y, floats(t)));
            return match op {
                Bin::Add => self.b.ins().fadd(x, y),
                Bin::Sub => self.b.ins().fsub(x, y),
                Bin::Mul => self.b.ins().fmul(x, y),
                _ => self.b.ins().fdiv(x, y),
            };
        }
        let signed = t.kind == Kind::I;
        let cc = match (op, signed) {
            (Bin::Add, _) => return self.b.ins().iadd(x, y),
            (Bin::Sub, _) => return self.b.ins().isub(x, y),
            (Bin::Mul, _) => return self.b.ins().imul(x, y),
            (Bin::And, _) => return self.b.ins().band(x, y),
            (Bin::Or, _) => return self.b.ins().bor(x, y),
            (Bin::Xor, _) => return self.b.ins().bxor(x, y),
            (Bin::Shl | Bin::Shr | Bin::Div | Bin::Rem, _) => return self.shift(op, signed, x, y, 16 / t.size),
            (Bin::Eq, _) => IntCC::Equal,
            (Bin::Ne, _) => IntCC::NotEqual,
            (Bin::Lt, true) => IntCC::SignedLessThan,
            (Bin::Le, true) => IntCC::SignedLessThanOrEqual,
            (Bin::Gt, true) => IntCC::SignedGreaterThan,
            (Bin::Ge, true) => IntCC::SignedGreaterThanOrEqual,
            (Bin::Lt, _) => IntCC::UnsignedLessThan,
            (Bin::Le, _) => IntCC::UnsignedLessThanOrEqual,
            (Bin::Gt, _) => IntCC::UnsignedGreaterThan,
            (Bin::Ge, _) => IntCC::UnsignedGreaterThanOrEqual,
        };
        self.b.ins().icmp(cc, x, y)
    }
    /// Each lane has its own shift, which the processor does not know how to do before AVX2.
    fn shift(&mut self, op: Bin, signed: bool, x: Value, y: Value, n: u8) -> Value {
        let mut r = x;
        for i in 0..n {
            let (v, by) = (self.b.ins().extractlane(x, i), self.b.ins().extractlane(y, i));
            let v = match (op, signed) {
                (Bin::Shl, _) => self.b.ins().ishl(v, by),
                (_, true) => self.b.ins().sshr(v, by),
                _ => self.b.ins().ushr(v, by),
            };
            r = self.b.ins().insertlane(r, v, i);
        }
        r
    }
}
fn floats(t: Num) -> Type {
    if t.size == 4 { F32X4 } else { F64X2 }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::codegen::{
        jit,
        values::{arith, trunc},
    };

    const X: u128 = 0x7fff_8000_0001_ff80_7f80_00ff_8001_0203;
    const Y: u128 = 0x7fff_0003_ffff_ff80_0102_8001_7f05_0003;

    /// Runs an operation in machine code; `None` if it was left to the helper function.
    fn run(op: Simd, t: Num, args: &[(Val, u32)], ret: usize) -> Option<u128> {
        let reg = |base| Lp { base, steps: [].into() };
        // The first operands are registers, the result too.
        let mut ops = vec![];
        let mut vals = vec![];
        for (i, (v, n)) in args.iter().enumerate() {
            if *n == 4 {
                vals.push(v.clone());
            } else if let Val::M(_) = v {
                vals.push(v.clone());
            } else {
                let r = reg(16 + 16 * i as u32);
                ops.push(Op::Copy { d: r.clone(), s: v.clone(), n: *n as usize });
                vals.push(Val::P(r));
            }
        }
        ops.push(Op::Native {
            f: Rc::new(|_, _| Err("helper function".into())),
            args: vals.into(),
            sizes: args.iter().map(|a| a.1).collect(),
            d: reg(0),
            ret,
            direct: Some(Direct::Simd(op, t)),
        });
        ops.push(Op::Return);
        let ir = Ir {
            blocks: vec![ops],
            locals: (0..4).map(|i| (i * 16, 16)).collect(),
            frame: 64,
            roots: vec![],
            inlined: vec![],
            weight: 0,
        };
        let code = Code { opt: Some(Box::new(ir)), frame: 64, align: 16, ret, ..Default::default() };
        let quiet = 0u64;
        let at = &raw const quiet as usize;
        let done = jit::build(&code, at, at).expect("translated").take(true).expect("compiled");
        let Op::Jit { f, .. } = done.ops[0] else { panic!("entry expected") };
        let mut frame = [0u128; 4];
        let r = unsafe {
            let f: extern "C" fn(*mut u8, u32, usize) -> u32 = std::mem::transmute(f);
            f(frame.as_mut_ptr().cast(), 0, 0)
        };
        (r == jit::DONE).then(|| trunc(frame[0], ret as u8))
    }
    fn lane(v: u128, t: Num, i: usize) -> u128 {
        trunc(v >> (i * t.size as usize * 8), t.size)
    }
    fn join(t: Num, f: impl Fn(usize) -> u128) -> u128 {
        (0..16 / t.size as usize).map(|i| trunc(f(i), t.size) << (i * t.size as usize * 8)).sum()
    }
    fn ints() -> impl Iterator<Item = Num> {
        [Kind::U, Kind::I].into_iter().flat_map(|kind| [1, 2, 4, 8].map(|size| Num { kind, size }))
    }
    fn v(x: u128) -> (Val, u32) {
        (Val::c(x), 16)
    }

    #[test]
    fn lane_by_lane() {
        use Bin::*;
        for t in ints() {
            for op in [Add, Sub, Mul, And, Or, Xor, Shl, Shr, Eq, Ne, Lt, Le, Gt, Ge] {
                if t.size == 1 && matches!(op, Mul | Shl | Shr) {
                    continue;
                }
                let want = join(t, |i| {
                    let r = arith(op, t, lane(X, t, i), lane(Y, t, i), t).0;
                    if op.is_cmp() { r.wrapping_neg() } else { r }
                });
                assert_eq!(run(Simd::Bin(op), t, &[v(X), v(Y)], 16), Some(want), "{op:?} {t:?}");
            }
            assert_eq!(run(Simd::Neg, t, &[v(X)], 16), Some(join(t, |i| lane(X, t, i).wrapping_neg())), "{t:?}");
        }
    }
    #[test]
    fn floats_lane_by_lane() {
        let x = [1.5f32, -2.5, 3.0, -0.0].map(f32::to_bits);
        let (x, y) = (unsafe { std::mem::transmute::<[u32; 4], u128>(x) }, 0x4000_0000_3f80_0000_4000_0000_3f80_0000);
        for t in [4, 8].map(|size| Num { kind: Kind::F, size }) {
            for op in [Bin::Add, Bin::Sub, Bin::Mul, Bin::Div] {
                let want = join(t, |i| arith(op, t, lane(x, t, i), lane(y, t, i), t).0);
                assert_eq!(run(Simd::Bin(op), t, &[v(x), v(y)], 16), Some(want), "{op:?} {t:?}");
            }
            let sign = 1 << (t.size * 8 - 1);
            assert_eq!(run(Simd::Neg, t, &[v(x)], 16), Some(join(t, |i| lane(x, t, i) ^ sign)));
        }
    }
    #[test]
    fn whole_vectors() {
        for t in ints() {
            let (n, bits) = (16 / t.size as usize, t.size as usize * 8);
            let mask = join(t, |i| if i % 3 == 0 { u128::MAX } else { 0 });
            assert_eq!(run(Simd::Splat, t, &[(Val::c(0x85), t.size as u32)], 16), Some(join(t, |_| 0x85)));
            let signs = (0..n).map(|i| (lane(X, t, i) >> (bits - 1)) << i).sum();
            assert_eq!(run(Simd::Bitmask, t, &[v(X)], n.div_ceil(8)), Some(signs), "{t:?}");
            assert_eq!(run(Simd::Select, t, &[v(mask), v(X), v(Y)], 16), Some(X & mask | Y & !mask));
            for (x, any, all) in [(0, 0, 0), (mask, 1, 0), (u128::MAX, 1, 1)] {
                assert_eq!((run(Simd::Any, t, &[v(x)], 1), run(Simd::All, t, &[v(x)], 1)), (Some(any), Some(all)));
            }
            assert_eq!(run(Simd::Same, t, &[v(X)], 16), Some(X));
            for i in [0, n - 1] {
                let k = (Val::c(i as u128), 4);
                // Four bytes are constants in `run`.
                assert_eq!(run(Simd::Extract, t, &[v(X), k.clone()], t.size as usize), Some(lane(X, t, i)));
                let want = join(t, |j| if i == j { 0x42 } else { lane(X, t, j) });
                assert_eq!(run(Simd::Insert, t, &[v(X), k, (Val::c(0x42), t.size as u32)], 16), Some(want));
            }
            // Outside the vector: left to the helper function.
            assert_eq!(run(Simd::Extract, t, &[v(X), (Val::c(n as u128), 4)], t.size as usize), None);
            let order: Vec<u32> = (0..n as u32).map(|i| (i * 7 + 3) % (2 * n as u32)).collect();
            let want = join(t, |i| {
                let k = order[i] as usize;
                if k < n { lane(X, t, k) } else { lane(Y, t, k - n) }
            });
            let k = (Val::M(order.as_ptr().cast()), 4 * n as u32);
            assert_eq!(run(Simd::Shuffle, t, &[v(X), v(Y), k], 16), Some(want), "{t:?}");
        }
    }
    #[test]
    fn saturation() {
        let t = |kind| Num { kind, size: 1 };
        let x = u128::from_le_bytes([200; 16]);
        let y = u128::from_le_bytes([100; 16]);
        for (op, kind, a, b, want) in [
            (Bin::Add, Kind::U, x, y, 255u8),
            (Bin::Sub, Kind::U, y, x, 0),
            (Bin::Add, Kind::I, y, y, 127),
            (Bin::Sub, Kind::I, x, y, 128),
        ] {
            let got = run(Simd::Saturating(op), t(kind), &[v(a), v(b)], 16);
            assert_eq!(got, Some(u128::from_le_bytes([want; 16])), "{op:?} {kind:?}");
        }
    }
}
