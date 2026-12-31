//! Intrinsics on integers and memory, done without leaving the machine code.
use cranelift_codegen::ir::{InstBuilder, Value, condcodes::IntCC, types::*};

use super::{Gen, MEM, fill, int, same};
use crate::{
    codegen::{
        bytecode::*,
        values::{Kind, Num},
    },
    il::Bin,
};

extern "C" fn order(x: *const u8, y: *const u8, n: usize) -> i32 {
    unsafe { std::slice::from_raw_parts(x, n).cmp(std::slice::from_raw_parts(y, n)) as i32 }
}

impl<'db> Gen<'_, 'db> {
    /// False, before any instruction: the operation is left to the closure.
    pub(super) fn number(&mut self, op: Direct, args: &[Val], sizes: &[u32], d: &Lp, ret: usize) -> bool {
        let words = sizes.iter().all(|n| *n == 8);
        let r = match op {
            Direct::Int(op, t) => {
                let (Some(_), Some(out)) = (int(t.size as usize), int(ret)) else { return false };
                let r = self.integer(op, t, args, sizes);
                self.fit(r, out)
            }
            Direct::Distance(size) if words => {
                let (x, y) = (self.val(&args[0], 8), self.val(&args[1], 8));
                let n = self.b.ins().isub(x, y);
                if size.is_power_of_two() {
                    let by = self.c(size.trailing_zeros() as i64);
                    self.b.ins().sshr(n, by)
                } else {
                    let size = self.c(size as i64);
                    self.b.ins().sdiv(n, size)
                }
            }
            Direct::Order if words => {
                let args = [0, 1, 2].map(|i| self.val(&args[i], 8));
                self.call(order as *const () as usize, &args, Some(I32)).unwrap()
            }
            Direct::Equal(n) if words => {
                let (x, y) = (self.val(&args[0], 8), self.val(&args[1], 8));
                self.equal(x, y, n)
            }
            Direct::Fill(size) if sizes == [8, 1, 8] => {
                let (to, v) = (self.val(&args[0], 8), self.val(&args[1], 1));
                let v = self.wide(v, false);
                match &args[2] {
                    Val::C(c) if (c.get() as u64 as usize).checked_mul(size).is_some_and(|n| n <= 64) => {
                        let ones = self.c(0x0101_0101_0101_0101);
                        let v = self.b.ins().imul(v, ones);
                        for (o, k) in self.pieces(None, (c.get() as usize * size) as u32) {
                            let v = self.fit(v, int(k as usize).unwrap());
                            self.b.ins().store(MEM, v, to, o as i32);
                        }
                    }
                    n => {
                        let n = self.val(n, 8);
                        let n = self.muli(n, size);
                        self.call(fill as *const () as usize, &[to, v, n], None);
                    }
                }
                return true;
            }
            _ => return false,
        };
        self.write(d, ret as u32, r);
        true
    }
    fn equal(&mut self, x: Value, y: Value, n: usize) -> Value {
        if n > 32 {
            let n = self.c(n as i64);
            return self.call(same as *const () as usize, &[x, n, y, n], Some(I8)).unwrap();
        }
        let mut all = self.c(0);
        for (o, k) in self.pieces(None, n as u32) {
            let t = int(k as usize).unwrap();
            let (a, b) = (self.b.ins().load(t, MEM, x, o as i32), self.b.ins().load(t, MEM, y, o as i32));
            let other = self.b.ins().bxor(a, b);
            let other = self.wide(other, false);
            all = self.b.ins().bor(all, other);
        }
        self.b.ins().icmp_imm_u(IntCC::Equal, all, 0)
    }
    fn integer(&mut self, op: Int, t: Num, args: &[Val], sizes: &[u32]) -> Value {
        let (size, signed) = (t.size as u32, t.kind == Kind::I);
        let x = self.val(&args[0], size);
        match op {
            Int::Ones => self.b.ins().popcnt(x),
            Int::LeadingZeros => self.b.ins().clz(x),
            Int::TrailingZeros => self.b.ins().ctz(x),
            Int::SwapBytes if size == 1 => x,
            Int::SwapBytes => self.b.ins().bswap(x),
            Int::ReverseBits => self.b.ins().bitrev(x),
            // Cranelift too only looks at the low bits of the number.
            Int::RotateLeft | Int::RotateRight => {
                let n = self.val(&args[1], sizes[1]);
                if let Int::RotateLeft = op { self.b.ins().rotl(x, n) } else { self.b.ins().rotr(x, n) }
            }
            Int::And => {
                let y = self.val(&args[1], size);
                self.b.ins().band(x, y)
            }
            Int::Order => {
                let y = self.val(&args[1], size);
                let (more, less) = if signed {
                    (IntCC::SignedGreaterThan, IntCC::SignedLessThan)
                } else {
                    (IntCC::UnsignedGreaterThan, IntCC::UnsignedLessThan)
                };
                let (more, less) = (self.b.ins().icmp(more, x, y), self.b.ins().icmp(less, x, y));
                self.b.ins().isub(more, less)
            }
            Int::Saturating(op) => {
                let (r, over) = self.arith(op, t, t, &args[0], &args[1], true).expect("integers");
                let (ty, bits) = (int(size as usize).unwrap(), size * 8);
                let limit = if signed {
                    // The bound on the side of the first operand: its sign, repeated, reverses the largest value.
                    let by = self.c(bits as i64 - 1);
                    let sign = self.b.ins().sshr(x, by);
                    let max = self.k(ty, (1 << (bits - 1)) - 1);
                    self.b.ins().bxor(sign, max)
                } else {
                    self.k(ty, if op == Bin::Add { (1 << bits) - 1 } else { 0 })
                };
                self.b.ins().select(over.expect("checked"), limit, r)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::{
        jit::tests::run,
        values::{arith, sext, trunc},
    };

    #[test]
    fn integers() {
        let values = [
            0u128,
            1,
            2,
            0x7f,
            0x80,
            0xff,
            0x7fff,
            0x8000,
            0x1234_5678,
            0x8000_0000,
            0x0123_4567_89ab_cdef,
            1 << 63,
            !0,
        ];
        for t in [Kind::U, Kind::I].into_iter().flat_map(|kind| [1, 2, 4, 8].map(|size| Num { kind, size })) {
            let (n, b) = (t.size, t.size as u32 * 8);
            for x in values.map(|x| trunc(x, n)) {
                let v = |x| (Val::c(x), n as u32);
                let one = |op, ret| run(Direct::Int(op, t), &[v(x)], ret);
                assert_eq!(one(Int::Ones, 4), Some(x.count_ones() as u128));
                assert_eq!(one(Int::LeadingZeros, 4), Some((x.leading_zeros() - (128 - b)) as u128));
                assert_eq!(one(Int::TrailingZeros, 4), Some(x.trailing_zeros().min(b) as u128));
                assert_eq!(one(Int::SwapBytes, n as usize), Some(x.swap_bytes() >> (128 - b)));
                assert_eq!(one(Int::ReverseBits, n as usize), Some(x.reverse_bits() >> (128 - b)));
                for by in [0, 1, 7, b - 1, b, b + 3] {
                    let k = by % b;
                    let (left, right) = (trunc(x << k | x >> (b - k), n), trunc(x >> k | x << (b - k), n));
                    let two = |op| run(Direct::Int(op, t), &[v(x), (Val::c(by as u128), 4)], n as usize);
                    assert_eq!((two(Int::RotateLeft), two(Int::RotateRight)), (Some(left), Some(right)), "{x:x} {by}");
                }
                for y in values.map(|y| trunc(y, n)) {
                    let two = |op, ret| run(Direct::Int(op, t), &[v(x), v(y)], ret);
                    let less = arith(Bin::Lt, t, x, y, t).0 != 0;
                    assert_eq!(
                        two(Int::Order, 1),
                        Some(if less { 255 } else { (x != y) as u128 }),
                        "{t:?} {x:x} {y:x}"
                    );
                    assert_eq!(two(Int::And, n as usize), Some(x & y));
                    for op in [Bin::Add, Bin::Sub] {
                        let (a, b) = if t.kind == Kind::I { (sext(x, n), sext(y, n)) } else { (x as i128, y as i128) };
                        let r = if op == Bin::Add { a + b } else { a - b };
                        let (min, max) = if t.kind == Kind::I {
                            (-(1i128 << (n * 8 - 1)), (1i128 << (n * 8 - 1)) - 1)
                        } else {
                            (0, (1i128 << (n as u32 * 8)) - 1)
                        };
                        let want = trunc(r.clamp(min, max) as u128, n);
                        assert_eq!(two(Int::Saturating(op), n as usize), Some(want), "{op:?} {t:?} {x:x} {y:x}");
                    }
                }
            }
        }
    }
    #[test]
    fn memory() {
        let a: Vec<u8> = (0..80).collect();
        let word = |x: usize| (Val::c(x as u128), 8);
        let p = |v: &[u8]| word(v.as_ptr() as usize);
        for n in [0, 1, 2, 3, 7, 8, 13, 16, 31, 32, 33, 80] {
            assert_eq!(run(Direct::Equal(n), &[p(&a), p(&a.clone())], 1), Some(1));
            for i in [0, n / 2, n.saturating_sub(1)] {
                let mut b = a.clone();
                b[i] ^= 0x80;
                assert_eq!(run(Direct::Equal(n), &[p(&a), p(&b)], 1), Some((i >= n) as u128), "{n} {i}");
                let want = a[..n].cmp(&b[..n]) as i32 as u32 as u128;
                assert_eq!(run(Direct::Order, &[p(&a), p(&b), word(n)], 4), Some(want), "{n} {i}");
            }
            for size in [1, 4] {
                let mut b = a.clone();
                run(Direct::Fill(size), &[p(&b), (Val::c(0xa5), 1), word(n / size)], 0).unwrap();
                let end = n / size * size;
                assert!(b[..end].iter().all(|x| *x == 0xa5) && b[end..] == a[end..], "{n} {size}");
                b.clear();
            }
        }
        for size in [1, 8, 24] {
            let far = |x: usize, y: usize| run(Direct::Distance(size), &[word(x), word(y)], 8);
            assert_eq!((far(4096 + 5 * size, 4096), far(4096, 4096 + size)), (Some(5), Some(u64::MAX as u128)));
        }
    }
}
