//! Tests: the interpreter, the specialized operations and the machine code compute the same thing as Rust.
//!
//! These are three implementations of the same table; a function goes from one to the next as it heats up, so a difference
//! would change the behavior of a program while it runs.
use crate::{
    codegen::{bytecode::*, fast, jit, ops::pure, opt, values::*},
    il::{Bin, Un},
};

/// Places in the frame: result, overflow (same register), operands, then what `fast` uses.
const D: u32 = 0;
const F: u32 = 16;
const A: u32 = 32;
const B: u32 = 48;
const FRAME: usize = 64;
type Buf = [u128; 8];

const INTS: [Bin; 10] =
    [Bin::Add, Bin::Sub, Bin::Mul, Bin::Div, Bin::Rem, Bin::And, Bin::Or, Bin::Xor, Bin::Shl, Bin::Shr];
const FLOATS: [Bin; 5] = [Bin::Add, Bin::Sub, Bin::Mul, Bin::Div, Bin::Rem];
const CMPS: [Bin; 6] = [Bin::Eq, Bin::Ne, Bin::Lt, Bin::Le, Bin::Gt, Bin::Ge];

fn n(kind: Kind, size: u8) -> Num {
    Num { kind, size }
}
fn ints() -> Vec<Num> {
    [Kind::U, Kind::I].into_iter().flat_map(|k| [1, 2, 4, 8, 16].map(|s| n(k, s))).collect()
}
fn floats() -> [Num; 2] {
    [n(Kind::F, 4), n(Kind::F, 8)]
}
fn values(t: Num) -> Vec<u128> {
    if t.kind == Kind::F {
        let v = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.5,
            2.5,
            -2.5,
            127.9,
            255.5,
            -129.0,
            65536.0,
            2147483648.0,
            4294967295.0,
            9.3e18,
            -9.3e18,
            1.9e19,
            1e38,
            -1e39,
            1e300,
            1e-40,
            f64::MAX,
            f64::MIN_POSITIVE,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        return v
            .iter()
            .map(|x| if t.size == 4 { (*x as f32).to_bits() as u128 } else { x.to_bits() as u128 })
            .collect();
    }
    let top = 1u128 << (t.size as u32 * 8 - 1);
    let mut v: Vec<u128> = [
        0,
        1,
        2,
        3,
        7,
        8,
        31,
        32,
        63,
        64,
        100,
        0x5555_5555_5555_5555_5555_5555_5555_5555,
        top - 1,
        top,
        top + 1,
        u128::MAX,
        u128::MAX - 1,
        u128::MAX - 6,
    ]
    .iter()
    .map(|x| trunc(*x, t.size))
    .collect();
    v.sort();
    v.dedup();
    v
}
fn at(base: u32) -> Lp {
    Lp { base, steps: [].into() }
}
fn reg(base: u32) -> Val {
    Val::P(at(base))
}

/// Runs an operation in the three ways. What follows an operand in its register is not zero.
struct Ways {
    slow: Op<'static>,
    fast: Vec<Op<'static>>,
    jit: extern "C" fn(*mut u8, u32, *const ()) -> u32,
}
impl Ways {
    fn new(op: Op<'static>) -> Ways {
        static ZERO: usize = 0;
        let mut code = Code {
            ops: vec![op.clone(), Op::Return],
            starts: vec![0],
            locals: vec![(D, 32), (A, 16), (B, 16)],
            frame: FRAME,
            align: 16,
            ret: 32,
            ..Default::default()
        };
        code.opt = Some(Box::new(opt::build(&code)));
        let zero = &raw const ZERO as usize;
        let built = jit::build(&code, zero, zero).and_then(|p| p.take(true)).expect("compiled");
        let Op::Jit { f, entry: 0 } = built.ops[0] else { panic!("entry of the machine code") };
        let mut fast = vec![];
        fast::select(op.clone(), FRAME as u32, &mut fast);
        Ways {
            slow: op,
            fast,
            jit: unsafe { std::mem::transmute::<usize, extern "C" fn(*mut u8, u32, *const ()) -> u32>(f) },
        }
    }
    fn run(&self, a: (u128, u8), b: (u128, u8)) -> [Buf; 3] {
        let dirty = |(v, n): (u128, u8)| if n == 16 { v } else { v | u128::MAX << (n as u32 * 8) };
        let mut all = [[0xA5A5_A5A5u128; 8]; 3];
        for f in &mut all {
            (f[A as usize / 16], f[B as usize / 16]) = (dirty(a), dirty(b));
        }
        let p = all.each_mut().map(|f| f.as_mut_ptr() as *mut u8);
        unsafe {
            pure(&self.slow, p[0]);
            for op in &self.fast {
                if let Op::Fast { f, k } = op { f(p[1], k) } else { pure(op, p[1]) }
            }
            // A thread without a stack: nothing here calls.
            assert_eq!((self.jit)(p[2], 0, [0u64; 64].as_ptr().cast()), jit::DONE);
        }
        all
    }
    /// `flag`: also compares the overflow.
    fn check(&self, what: &str, a: (u128, u8), b: (u128, u8), out: Num, want: u128, flag: Option<bool>) {
        for (f, who) in self.run(a, b).iter().zip(["interpreter", "fast", "jit"]) {
            let got = trunc(f[D as usize / 16], out.size);
            assert!(
                same(out, got, want),
                "{who}: {what} on {:#x}, {:#x} gives {got:#x} instead of {want:#x}",
                a.0,
                b.0
            );
            if let Some(o) = flag {
                assert_eq!(f[F as usize / 16] as u8, o as u8, "{who}: overflow of {what} on {:#x}, {:#x}", a.0, b.0);
            }
        }
    }
}
/// The translation puts tests before each division (`Lower::arith_op`): the machine code relies on it, and faults without them.
fn refused(op: Bin, t: Num, x: u128, y: u128) -> bool {
    t.kind != Kind::F
        && matches!(op, Bin::Div | Bin::Rem)
        && (y == 0 || t.kind == Kind::I && y == trunc(u128::MAX, t.size) && x == 1 << (t.size as u32 * 8 - 1))
}
/// The bits of a NaN are free.
fn same(t: Num, x: u128, y: u128) -> bool {
    let nan = |x: u128| match (t.kind, t.size) {
        (Kind::F, 4) => f32::from_bits(x as u32).is_nan(),
        (Kind::F, _) => f64::from_bits(x as u64).is_nan(),
        _ => false,
    };
    x == y || nan(x) && nan(y)
}

fn binary(op: Bin, t: Num, u: Num, checked: bool) {
    let out = if op.is_cmp() { n(Kind::U, 1) } else { t };
    let make = |a: Val, b: Val| {
        Ways::new(if checked {
            Op::Checked { op, t, u, f: at(F), d: at(D), a, b }
        } else {
            Op::Bin { op, t, u, d: at(D), a, b }
        })
    };
    let regs = make(reg(A), reg(B));
    let one = |w: &Ways, x: u128, y: u128, how: &str| {
        if refused(op, t, x, y) {
            return;
        }
        let (r, o) = arith(op, t, x, y, u);
        w.check(
            &format!("{op:?} {t:?} {u:?} ({how})"),
            (x, t.size),
            (y, u.size),
            out,
            trunc(r, out.size),
            checked.then_some(o),
        );
    };
    for x in values(t) {
        for y in values(u) {
            one(&regs, x, y, "registers");
        }
    }
    // The shape with a constant is chosen at translation: one function per constant, hence fewer of them.
    for c in values(u).into_iter().step_by(4) {
        let w = make(reg(A), Val::c(c));
        for x in values(t) {
            one(&w, x, c, "constant on the right");
        }
    }
    for c in values(t).into_iter().step_by(6) {
        let w = make(Val::c(c), reg(B));
        for y in values(u) {
            one(&w, c, y, "constant on the left");
        }
    }
}

#[test]
fn integers() {
    for t in ints() {
        for op in INTS.into_iter().chain(CMPS) {
            let us = if matches!(op, Bin::Shl | Bin::Shr) {
                vec![n(Kind::U, 4), n(Kind::I, 1), n(Kind::U, 8)]
            } else {
                vec![t]
            };
            for u in us {
                binary(op, t, u, false);
                if !op.is_cmp() && !matches!(op, Bin::Div | Bin::Rem) {
                    binary(op, t, u, true);
                }
            }
        }
    }
}
#[test]
fn floating_point() {
    for t in floats() {
        for op in FLOATS.into_iter().chain(CMPS) {
            binary(op, t, t, false);
        }
    }
}
#[test]
fn wide_pointers() {
    let t = n(Kind::Fat, 16);
    for op in CMPS {
        for (x, y) in [(1u128, 2u128), (1 << 64, 2), (2, 1 << 64), (5, 5), (u128::MAX, 0)] {
            let w = Ways::new(Op::Bin { op, t, u: t, d: at(D), a: reg(A), b: reg(B) });
            // Address first, then metadata.
            let key = |v: u128| (v as u64, (v >> 64) as u64);
            let want = match op {
                Bin::Eq => x == y,
                Bin::Ne => x != y,
                Bin::Lt => key(x) < key(y),
                Bin::Le => key(x) <= key(y),
                Bin::Gt => key(x) > key(y),
                _ => key(x) >= key(y),
            };
            w.check(&format!("{op:?} pointers"), (x, 16), (y, 16), n(Kind::U, 1), want as u128, None);
        }
    }
}
#[test]
fn conversions() {
    let all: Vec<Num> = ints().into_iter().chain(floats()).collect();
    for from in &all {
        for to in &all {
            let w = Ways::new(Op::Conv { from: *from, to: *to, d: at(D), a: reg(A) });
            for x in values(*from) {
                w.check(
                    &format!("{from:?} as {to:?}"),
                    (x, from.size),
                    (0, 16),
                    *to,
                    trunc(convert(*from, *to, x), to.size),
                    None,
                );
            }
        }
    }
}
#[test]
fn unary() {
    for t in ints() {
        let mask = |v: u128| trunc(v, t.size);
        for op in [Un::Not, Un::Neg] {
            let w = Ways::new(Op::Un { op, t, d: at(D), a: reg(A) });
            for x in values(t) {
                w.check(
                    &format!("{op:?} {t:?}"),
                    (x, t.size),
                    (0, 16),
                    t,
                    mask(if op == Un::Not { !x } else { x.wrapping_neg() }),
                    None,
                );
            }
        }
    }
    // A size of zero: a boolean.
    let w = Ways::new(Op::Un { op: Un::Not, t: n(Kind::U, 0), d: at(D), a: reg(A) });
    for x in [0, 1] {
        w.check("!bool", (x, 1), (0, 16), n(Kind::U, 1), 1 - x, None);
    }
}

/// The table above only compares the three ways with `arith` and `convert`: these are compared with rustc.
#[test]
fn reference_is_rust() {
    macro_rules! to { ($t:ident, $n:expr, $x:expr; $($d:ident $e:ident $l:ident),*) => { $(
        assert_eq!(trunc(convert($n, n(Kind::$l, size_of::<$d>() as u8), $x), size_of::<$d>() as u8), $x as $t as $d as $e as u128, "{} as {} on {:#x}", stringify!($t), stringify!($d), $x);
    )* } }
    macro_rules! ints { ($($t:ident $u:ident $k:ident),*) => { $( {
        let t = n(Kind::$k, size_of::<$t>() as u8);
        let bits = |v: $t| v as $u as u128;
        for x in values(t) { for y in values(t) {
            let (a, b) = (x as $t, y as $t);
            let two = |(v, o): ($t, bool)| (bits(v), o);
            for (op, want) in [(Bin::Add, two(a.overflowing_add(b))), (Bin::Sub, two(a.overflowing_sub(b))), (Bin::Mul, two(a.overflowing_mul(b))), (Bin::Div, two(a.overflowing_div(if b == 0 { 1 } else { b }))), (Bin::Rem, two(a.overflowing_rem(if b == 0 { 1 } else { b }))),
                (Bin::And, (bits(a & b), false)), (Bin::Or, (bits(a | b), false)), (Bin::Xor, (bits(a ^ b), false)), (Bin::Lt, ((a < b) as u128, false)), (Bin::Ge, ((a >= b) as u128, false)), (Bin::Eq, ((a == b) as u128, false))] {
                if refused(op, t, x, y) { continue; }
                let (r, o) = arith(op, t, x, y, t);
                let r = trunc(r, if op.is_cmp() { 1 } else { t.size });
                assert_eq!((r, o), want, "{op:?} {} on {a}, {b}", stringify!($t));
            }
        }
            for s in [0u32, 1, 7, 8, 31, 32, 63, 64, 127, 128, 255] {
                for (op, want) in [(Bin::Shl, (x as $t).overflowing_shl(s)), (Bin::Shr, (x as $t).overflowing_shr(s))] {
                    let (r, o) = arith(op, t, x, s as u128, n(Kind::U, 4));
                    assert_eq!((trunc(r, t.size), o), (bits(want.0), want.1), "{op:?} {} on {x:#x}, {s}", stringify!($t));
                }
            }
            to!($t, t, x; u8 u8 U, i8 u8 I, u16 u16 U, i16 u16 I, u32 u32 U, i32 u32 I, u64 u64 U, i64 u64 I, u128 u128 U, i128 u128 I);
            assert_eq!(convert(t, n(Kind::F, 4), x), (x as $t as f32).to_bits() as u128);
            assert_eq!(convert(t, n(Kind::F, 8), x), (x as $t as f64).to_bits() as u128);
        }
        for f in floats() { for x in values(f) {
            let want = if f.size == 4 { f32::from_bits(x as u32) as $t } else { f64::from_bits(x as u64) as $t };
            assert_eq!(trunc(convert(f, t, x), t.size), bits(want), "f{} as {} on {x:#x}", f.size as u32 * 8, stringify!($t));
        } }
    } )* } }
    ints!(u8 u8 U, i8 u8 I, u16 u16 U, i16 u16 I, u32 u32 U, i32 u32 I, u64 u64 U, i64 u64 I, u128 u128 U, i128 u128 I);
}
