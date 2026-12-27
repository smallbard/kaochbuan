//! Scalar values: reading, writing, arithmetic and conversions, as the interpreter, the optimizer and the intrinsics all
//! compute them.
use crate::il::Bin;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    U,
    I,
    F,
    Fat,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Num {
    pub kind: Kind,
    pub size: u8,
}
/// Reading and writing the discriminant.
#[derive(Debug, Clone)]
pub struct Tag {
    pub off: usize,
    pub size: u8,
    pub enc: Enc,
}
#[derive(Debug, Clone)]
pub enum Enc {
    /// Discriminant value of each variant.
    Direct(Box<[u128]>),
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        start: u128,
    },
    Single(u32),
}
pub fn trunc(v: u128, size: u8) -> u128 {
    if size >= 16 { v } else { v & ((1u128 << (size as u32 * 8)) - 1) }
}

#[inline(always)]
pub unsafe fn load(p: *const u8, n: u8) -> u128 {
    unsafe {
        match n {
            0 => 0,
            1 => *p as u128,
            2 => (p as *const u16).read_unaligned() as u128,
            4 => (p as *const u32).read_unaligned() as u128,
            8 => (p as *const u64).read_unaligned() as u128,
            16 => (p as *const u128).read_unaligned(),
            _ => {
                let mut b = 0u128;
                std::ptr::copy(p, &mut b as *mut u128 as *mut u8, n as usize);
                b
            }
        }
    }
}
#[inline(always)]
pub unsafe fn wr(p: *mut u8, v: u128, n: u8) {
    unsafe {
        match n {
            0 => {}
            1 => *p = v as u8,
            2 => (p as *mut u16).write_unaligned(v as u16),
            4 => (p as *mut u32).write_unaligned(v as u32),
            8 => (p as *mut u64).write_unaligned(v as u64),
            _ => std::ptr::copy(&v as *const u128 as *const u8, p, n as usize),
        }
    }
}
pub fn sext(v: u128, n: u8) -> i128 {
    if n == 0 || n >= 16 {
        v as i128
    } else {
        let s = 128 - n as u32 * 8;
        ((v << s) as i128) >> s
    }
}
/// Result (not truncated) and overflow.
pub fn arith(op: Bin, t: Num, a: u128, b: u128, u: Num) -> (u128, bool) {
    use Bin::*;
    macro_rules! float {
        ($f:ty, $b:ty) => {{
            let (x, y) = (<$f>::from_bits(a as $b), <$f>::from_bits(b as $b));
            let r = match op {
                Add => x + y,
                Sub => x - y,
                Mul => x * y,
                Div => x / y,
                Rem => x % y,
                Eq => return ((x == y) as u128, false),
                Ne => return ((x != y) as u128, false),
                Lt => return ((x < y) as u128, false),
                Le => return ((x <= y) as u128, false),
                Gt => return ((x > y) as u128, false),
                Ge => return ((x >= y) as u128, false),
                _ => unreachable!(),
            };
            (r.to_bits() as u128, false)
        }};
    }
    macro_rules! int {
        ($x:expr, $y:expr, $fits:expr) => {{
            let (x, y) = ($x, $y);
            let o = |(r, o): (_, bool)| (r as u128, o || !$fits(r));
            match op {
                Add => o(x.overflowing_add(y)),
                Sub => o(x.overflowing_sub(y)),
                Mul => o(x.overflowing_mul(y)),
                Div => {
                    if y == 0 {
                        (0, true)
                    } else {
                        o(x.overflowing_div(y))
                    }
                }
                Rem => {
                    if y == 0 {
                        (0, true)
                    } else {
                        o(x.overflowing_rem(y))
                    }
                }
                And => ((x & y) as u128, false),
                Or => ((x | y) as u128, false),
                Xor => ((x ^ y) as u128, false),
                Eq => ((x == y) as u128, false),
                Ne => ((x != y) as u128, false),
                Lt => ((x < y) as u128, false),
                Le => ((x <= y) as u128, false),
                Gt => ((x > y) as u128, false),
                Ge => ((x >= y) as u128, false),
                Shl | Shr => {
                    let bits = t.size as u128 * 8;
                    let n = (b & (bits - 1)) as u32;
                    (if op == Shl { (x << n) as u128 } else { (x >> n) as u128 }, trunc(b, u.size) >= bits)
                }
            }
        }};
    }
    match (t.kind, t.size) {
        (Kind::F, 4) => float!(f32, u32),
        (Kind::F, _) => float!(f64, u64),
        (Kind::I, n) => {
            int!(sext(a, n), sext(b, if matches!(op, Shl | Shr) { u.size } else { n }), |r: i128| sext(r as u128, n)
                == r)
        }
        // The address of a wide pointer weighs more than its metadata.
        (Kind::Fat, _) => int!(a.rotate_left(64), b.rotate_left(64), |_: u128| true),
        (Kind::U, n) => int!(a, b, |r: u128| trunc(r, n) == r),
    }
}
pub fn convert(f: Num, t: Num, x: u128) -> u128 {
    macro_rules! to_int {
        ($v:expr) => {{
            let v = $v;
            if t.kind == Kind::I {
                let (lo, hi) = (
                    sext(1u128 << (t.size as u32 * 8 - 1), t.size),
                    sext((1u128 << (t.size as u32 * 8 - 1)) - 1, t.size),
                );
                (v as i128).clamp(lo, hi) as u128
            } else {
                (v as u128).min(trunc(u128::MAX, t.size))
            }
        }};
    }
    match (f.kind, t.kind) {
        (Kind::F, Kind::F) => match (f.size, t.size) {
            (4, 8) => (f32::from_bits(x as u32) as f64).to_bits() as u128,
            (8, 4) => (f64::from_bits(x as u64) as f32).to_bits() as u128,
            _ => x,
        },
        (Kind::F, _) => {
            if f.size == 4 {
                to_int!(f32::from_bits(x as u32))
            } else {
                to_int!(f64::from_bits(x as u64))
            }
        }
        (k, Kind::F) => match (k == Kind::I, t.size) {
            (true, 4) => (sext(x, f.size) as f32).to_bits() as u128,
            (true, _) => (sext(x, f.size) as f64).to_bits() as u128,
            (false, 4) => (x as f32).to_bits() as u128,
            (false, _) => (x as f64).to_bits() as u128,
        },
        (Kind::I, _) => sext(x, f.size) as u128,
        _ => x,
    }
}
pub unsafe fn get_variant(p: *const u8, t: &Tag) -> u32 {
    match &t.enc {
        Enc::Single(v) => *v,
        Enc::Direct(d) => {
            let x = unsafe { load(p.add(t.off), t.size) };
            d.iter().position(|d| *d == x).unwrap_or(0) as u32
        }
        Enc::Niche { untagged, first, last, start } => {
            let r = trunc(unsafe { load(p.add(t.off), t.size) }.wrapping_sub(*start), t.size);
            if r <= (*last - *first) as u128 { *first + r as u32 } else { *untagged }
        }
    }
}
pub unsafe fn set_tag(p: *mut u8, t: &Tag, v: u32) {
    match &t.enc {
        Enc::Single(_) => {}
        Enc::Direct(d) => unsafe { wr(p.add(t.off), d[v as usize], t.size) },
        Enc::Niche { untagged, first, start, .. } => {
            if v != *untagged {
                unsafe { wr(p.add(t.off), start.wrapping_add((v - first) as u128), t.size) }
            }
        }
    }
}

/// Aligned addresses, sizes 1, 2, 4 or 8: the only ones `core` offers on this processor.
pub unsafe fn atomic_load(p: *const u8, d: *mut u8, n: u8) {
    use std::sync::atomic::{Ordering::SeqCst, *};
    macro_rules! go {
        ($a:ty, $t:ty) => {
            unsafe { (d as *mut $t).write_unaligned((*(p as *const $a)).load(SeqCst)) }
        };
    }
    match n {
        1 => go!(AtomicU8, u8),
        2 => go!(AtomicU16, u16),
        4 => go!(AtomicU32, u32),
        _ => go!(AtomicU64, u64),
    }
}
pub unsafe fn atomic_store(p: *mut u8, s: *const u8, n: u8) {
    use std::sync::atomic::{Ordering::SeqCst, *};
    macro_rules! go {
        ($a:ty, $t:ty) => {
            unsafe { (*(p as *const $a)).store((s as *const $t).read_unaligned(), SeqCst) }
        };
    }
    match n {
        1 => go!(AtomicU8, u8),
        2 => go!(AtomicU16, u16),
        4 => go!(AtomicU32, u32),
        _ => go!(AtomicU64, u64),
    }
}
