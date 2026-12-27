//! Operations specialized by type and by operand shape, without decoding at run time.
use crate::{
    code::*,
    il::{Bin, Un},
};

/// Operands: positions in the frame, offset, indexing step and constant.
#[derive(Clone, Copy, Default, Debug)]
pub struct K {
    pub d: u32,
    pub a: u32,
    pub b: u32,
    pub o: u32,
    pub s: u32,
    pub x: u32,
    pub c: u64,
}
pub type F = unsafe fn(*mut u8, &K);
/// Returns the condition, or the overflow.
pub type C = unsafe fn(*mut u8, &K) -> bool;

unsafe fn get<T: Copy>(b: *mut u8, o: u32) -> T {
    unsafe { (b.add(o as usize) as *const T).read_unaligned() }
}
unsafe fn put<T>(b: *mut u8, o: u32, v: T) {
    unsafe { (b.add(o as usize) as *mut T).write_unaligned(v) }
}

/// Address: `P & 1` follows a pointer, `P & 2` adds an index.
#[inline(always)]
unsafe fn ea<const P: u8>(b: *mut u8, k: &K) -> *mut u8 {
    unsafe {
        let mut p = if P & 1 != 0 { get::<*mut u8>(b, k.a) } else { b.add(k.a as usize) };
        if P & 2 != 0 {
            p = p.wrapping_add(get::<usize>(b, k.b).wrapping_mul(k.s as usize));
        }
        if P != 0 {
            p = p.wrapping_add(k.o as usize);
        }
        p
    }
}
unsafe fn ld<T: Copy, const P: u8>(b: *mut u8, k: &K) {
    unsafe { put(b, k.d, (ea::<P>(b, k) as *const T).read_unaligned()) }
}
unsafe fn st<T: Copy, const P: u8>(b: *mut u8, k: &K) {
    unsafe { (ea::<P>(b, k) as *mut T).write_unaligned(get(b, k.d)) }
}
unsafe fn ldn<const P: u8>(b: *mut u8, k: &K) {
    unsafe { std::ptr::copy(ea::<P>(b, k), b.add(k.d as usize), k.x as usize) }
}
unsafe fn stn<const P: u8>(b: *mut u8, k: &K) {
    unsafe { std::ptr::copy(b.add(k.d as usize), ea::<P>(b, k), k.x as usize) }
}
unsafe fn adr<const P: u8>(b: *mut u8, k: &K) {
    unsafe { put(b, k.d, ea::<P>(b, k)) }
}
unsafe fn cst<T: Copy, const P: u8>(b: *mut u8, k: &K) {
    unsafe { (ea::<P>(b, k) as *mut T).write_unaligned(*(&k.c as *const u64 as *const T)) }
}

macro_rules! by_shape { ($p:expr, $f:ident $(, $t:ty)?) => { match $p { 0 => $f::<$($t,)? 0> as F, 1 => $f::<$($t,)? 1>, 2 => $f::<$($t,)? 2>, _ => $f::<$($t,)? 3> } }; }
macro_rules! by_size {
    ($n:expr, $p:expr, $f:ident, $other:expr) => {
        match $n {
            1 => by_shape!($p, $f, u8),
            2 => by_shape!($p, $f, u16),
            4 => by_shape!($p, $f, u32),
            8 => by_shape!($p, $f, u64),
            16 => by_shape!($p, $f, u128),
            _ => $other,
        }
    };
}

fn shape(p: &Lp) -> Option<(u8, K)> {
    let u = |x: usize| u32::try_from(x).ok();
    let k = K { a: p.base, ..K::default() };
    Some(match *p.steps {
        [] => (0, k),
        [Step::Deref] => (1, k),
        [Step::Deref, Step::Off(o)] => (1, K { o: u(o)?, ..k }),
        [Step::Index { local, stride }] => (2, K { b: local, s: u(stride)?, ..k }),
        [Step::Index { local, stride }, Step::Off(o)] => (2, K { b: local, s: u(stride)?, o: u(o)?, ..k }),
        [Step::Deref, Step::Index { local, stride }] => (3, K { b: local, s: u(stride)?, ..k }),
        [Step::Deref, Step::Index { local, stride }, Step::Off(o)]
        | [Step::Deref, Step::Off(o), Step::Index { local, stride }] => {
            (3, K { b: local, s: u(stride)?, o: u(o)?, ..k })
        }
        [Step::Deref, Step::Off(p), Step::Index { local, stride }, Step::Off(o)] => {
            (3, K { b: local, s: u(stride)?, o: u(o.checked_add(p)?)?, ..k })
        }
        _ => return None,
    })
}

/// Right operand: a register or a constant.
macro_rules! rhs {
    ($t:ty, $b:expr, $k:expr, $r:expr) => {
        if $r { *(&$k.c as *const u64 as *const $t) } else { get::<$t>($b, $k.b) }
    };
}

macro_rules! arith {
    ($t:ty, $op:expr, $r:expr, $w:ident) => {{
        macro_rules! f {
            ($e:expr) => {{
                unsafe fn g<const R: bool>(b: *mut u8, k: &K) {
                    unsafe {
                        let (x, y): ($t, $t) = (get(b, k.a), rhs!($t, b, k, R));
                        let f: fn($t, $t) -> $t = $e;
                        put(b, k.d, f(x, y))
                    }
                }
                if $r { g::<true> as F } else { g::<false> }
            }};
        }
        $w!($op, f)
    }};
}
macro_rules! int_ops {
    ($op:expr, $f:ident) => {
        match $op {
            Bin::Add => $f!(|x, y| x.wrapping_add(y)),
            Bin::Sub => $f!(|x, y| x.wrapping_sub(y)),
            Bin::Mul => $f!(|x, y| x.wrapping_mul(y)),
            Bin::Div => $f!(|x, y| if y == 0 { 0 } else { x.wrapping_div(y) }),
            Bin::Rem => $f!(|x, y| if y == 0 { 0 } else { x.wrapping_rem(y) }),
            Bin::And => $f!(|x, y| x & y),
            Bin::Or => $f!(|x, y| x | y),
            Bin::Xor => $f!(|x, y| x ^ y),
            _ => return None,
        }
    };
}
macro_rules! float_ops {
    ($op:expr, $f:ident) => {
        match $op {
            Bin::Add => $f!(|x, y| x + y),
            Bin::Sub => $f!(|x, y| x - y),
            Bin::Mul => $f!(|x, y| x * y),
            Bin::Div => $f!(|x, y| x / y),
            Bin::Rem => $f!(|x, y| x % y),
            _ => return None,
        }
    };
}
/// Shifts: only the low byte of the number of bits counts.
macro_rules! shift_op {
    ($t:ty, $op:expr, $r:expr) => {{
        macro_rules! f {
            ($m:ident) => {{
                unsafe fn g<const R: bool>(b: *mut u8, k: &K) {
                    unsafe {
                        let (x, y): ($t, u8) = (get(b, k.a), rhs!(u8, b, k, R));
                        put(b, k.d, x.$m(y as u32))
                    }
                }
                if $r { g::<true> as F } else { g::<false> }
            }};
        }
        if $op == Bin::Shl { f!(wrapping_shl) } else { f!(wrapping_shr) }
    }};
}

/// Comparison: `W` writes the boolean, otherwise it is only returned.
macro_rules! cmp { ($t:ty, $op:expr, $r:expr) => {{
    macro_rules! f { ($o:tt) => {{
        unsafe fn g<const R: bool>(b: *mut u8, k: &K) -> bool { unsafe { let (x, y): ($t, $t) = (get(b, k.a), rhs!($t, b, k, R)); x $o y } }
        unsafe fn w<const R: bool>(b: *mut u8, k: &K) { unsafe { let r = g::<R>(b, k); put(b, k.d, r) } }
        if $r { (g::<true> as C, w::<true> as F) } else { (g::<false> as C, w::<false> as F) }
    }}; }
    match $op { Bin::Eq => f!(==), Bin::Ne => f!(!=), Bin::Lt => f!(<), Bin::Le => f!(<=), Bin::Gt => f!(>), _ => f!(>=) }
}}; }
macro_rules! over {
    ($t:ty, $op:expr, $r:expr) => {{
        macro_rules! f {
            ($m:ident) => {{
                unsafe fn g<const R: bool>(b: *mut u8, k: &K) -> bool {
                    unsafe {
                        let (x, y): ($t, $t) = (get(b, k.a), rhs!($t, b, k, R));
                        let (v, o) = x.$m(y);
                        put(b, k.d, v);
                        o
                    }
                }
                unsafe fn w<const R: bool>(b: *mut u8, k: &K) {
                    unsafe {
                        let o = g::<R>(b, k);
                        put(b, k.x, o)
                    }
                }
                if $r { (g::<true> as C, w::<true> as F) } else { (g::<false> as C, w::<false> as F) }
            }};
        }
        Some(match $op {
            Bin::Add => f!(overflowing_add),
            Bin::Sub => f!(overflowing_sub),
            Bin::Mul => f!(overflowing_mul),
            _ => return None,
        })
    }};
}
macro_rules! by_num { ($n:expr, $int:ident!($($i:tt)*), $float:expr) => { match ($n.kind, $n.size) {
    (Kind::U, 1) => $int!(u8, $($i)*), (Kind::U, 2) => $int!(u16, $($i)*), (Kind::U, 4) => $int!(u32, $($i)*), (Kind::U, 8) => $int!(u64, $($i)*),
    (Kind::I, 1) => $int!(i8, $($i)*), (Kind::I, 2) => $int!(i16, $($i)*), (Kind::I, 4) => $int!(i32, $($i)*), (Kind::I, 8) => $int!(i64, $($i)*),
    _ => $float,
} }; }

fn compute(op: Bin, t: Num, r: bool) -> Option<F> {
    if matches!(op, Bin::Shl | Bin::Shr) {
        return Some(by_num!(t, shift_op!(op, r), return None));
    }
    Some(by_num!(
        t,
        arith!(op, r, int_ops),
        match (t.kind, t.size) {
            (Kind::F, 4) => arith!(f32, op, r, float_ops),
            (Kind::F, 8) => arith!(f64, op, r, float_ops),
            _ => return None,
        }
    ))
}
fn compare(op: Bin, t: Num, r: bool) -> Option<(C, F)> {
    Some(by_num!(
        t,
        cmp!(op, r),
        match (t.kind, t.size) {
            (Kind::F, 4) => cmp!(f32, op, r),
            (Kind::F, 8) => cmp!(f64, op, r),
            _ => return None,
        }
    ))
}
fn overflow(op: Bin, t: Num, r: bool) -> Option<(C, F)> {
    by_num!(t, over!(op, r), None)
}

macro_rules! conv_to {
    ($f:ty, $t:expr) => {{
        macro_rules! c {
            ($t2:ty) => {{
                unsafe fn g(b: *mut u8, k: &K) {
                    unsafe { put(b, k.d, get::<$f>(b, k.a) as $t2) }
                }
                g as F
            }};
        }
        by_num!(
            $t,
            conv_c!(c),
            match ($t.kind, $t.size) {
                (Kind::F, 4) => c!(f32),
                (Kind::F, 8) => c!(f64),
                _ => return None,
            }
        )
    }};
}
macro_rules! conv_c {
    ($t:ty, $c:ident) => {
        $c!($t)
    };
}
macro_rules! conv_from {
    ($f:ty, $t:expr) => {
        conv_to!($f, $t)
    };
}
fn conversion(f: Num, t: Num) -> Option<F> {
    Some(by_num!(
        f,
        conv_from!(t),
        match (f.kind, f.size) {
            (Kind::F, 4) => conv_to!(f32, t),
            (Kind::F, 8) => conv_to!(f64, t),
            _ => return None,
        }
    ))
}

unsafe fn nz(b: *mut u8, k: &K) -> bool {
    unsafe { get::<u8>(b, k.a) != 0 }
}
unsafe fn not_bool(b: *mut u8, k: &K) {
    unsafe { put(b, k.d, get::<u8>(b, k.a) ^ 1) }
}

fn lp(base: u32) -> Lp {
    Lp { base, steps: [].into() }
}

fn push_f<'db>(f: F, k: K, out: &mut Vec<Op<'db>>) {
    out.push(Op::Fast { f, k });
}

fn copy<'db>(d: Lp, s: Val, n: usize, scratch: u32, out: &mut Vec<Op<'db>>) {
    let sized = matches!(n, 1 | 2 | 4 | 8 | 16);
    let x = n as u32;
    match (shape(&d), &s) {
        (Some((p, k)), Val::C(c)) if n <= 8 && sized => {
            return push_f(by_size!(n, p, cst, unreachable!()), K { c: c.get() as u64, ..k }, out);
        }
        (Some((0, dk)), Val::P(s)) => {
            if let Some((p, k)) = shape(s) {
                return push_f(by_size!(n, p, ld, by_shape!(p, ldn)), K { d: dk.a, x, ..k }, out);
            }
        }
        (Some((p, k)), Val::P(s)) if s.steps.is_empty() => {
            return push_f(by_size!(n, p, st, by_shape!(p, stn)), K { d: s.base, x, ..k }, out);
        }
        (Some((p, k)), Val::P(s)) if sized => {
            if let Some((q, j)) = shape(s) {
                push_f(by_size!(n, q, ld, unreachable!()), K { d: scratch, ..j }, out);
                return push_f(by_size!(n, p, st, unreachable!()), K { d: scratch, ..k }, out);
            }
        }
        _ => {}
    }
    out.push(Op::Copy { d, s, n });
}

/// Puts an operand in a register, and returns its place.
fn slot<'db>(v: &Val, n: u8, scratch: u32, out: &mut Vec<Op<'db>>) -> u32 {
    if let Val::P(p) = v
        && p.steps.is_empty()
    {
        return p.base;
    }
    copy(lp(scratch), v.clone(), n as usize, scratch, out);
    scratch
}
/// Two operands, a constant if any on the right. Returns the operation, reversed if needed.
fn operands<'db>(op: Bin, t: Num, u: Num, a: &Val, b: &Val, scratch: u32, out: &mut Vec<Op<'db>>) -> (Bin, bool, K) {
    let flip = match op {
        Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor | Bin::Eq | Bin::Ne => Some(op),
        Bin::Lt => Some(Bin::Gt),
        Bin::Gt => Some(Bin::Lt),
        Bin::Le => Some(Bin::Ge),
        Bin::Ge => Some(Bin::Le),
        _ => None,
    };
    let (op, a, b) = match (a, b, flip) {
        (Val::C(_), Val::P(_), Some(f)) => (f, b, a),
        _ => (op, a, b),
    };
    let ka = slot(a, t.size, scratch, out);
    match b {
        Val::C(c) => (op, true, K { a: ka, c: c.get() as u64, ..K::default() }),
        _ => (op, false, K { a: ka, b: slot(b, u.size, scratch + 16, out), ..K::default() }),
    }
}
/// Direct destination, or intermediate register followed by a write.
fn dest(d: &Lp, scratch: u32) -> u32 {
    if d.steps.is_empty() { d.base } else { scratch + 32 }
}
fn store<'db>(d: Lp, n: usize, scratch: u32, out: &mut Vec<Op<'db>>) {
    if !d.steps.is_empty() {
        copy(d, Val::P(lp(scratch + 32)), n, scratch, out);
    }
}

fn scalar(t: Num) -> bool {
    t.kind != Kind::Fat && matches!(t.size, 1 | 2 | 4 | 8)
}

pub fn select<'db>(op: Op<'db>, scratch: u32, out: &mut Vec<Op<'db>>) {
    match op {
        Op::Copy { d, s, n } => copy(d, s, n, scratch, out),
        Op::Addr { d, p, fat: false } if d.steps.is_empty() && shape(&p).is_some() => {
            let (s, k) = shape(&p).unwrap();
            push_f(by_shape!(s, adr), K { d: d.base, ..k }, out);
        }
        Op::Bin { op, t, u, d, a, b }
            if scalar(t)
                && scalar(u)
                && (if op.is_cmp() { compare(op, t, false).is_some() } else { compute(op, t, false).is_some() }) =>
        {
            let (op, r, k) = operands(op, t, u, &a, &b, scratch, out);
            let f = if op.is_cmp() { compare(op, t, r).unwrap().1 } else { compute(op, t, r).unwrap() };
            push_f(f, K { d: dest(&d, scratch), ..k }, out);
            store(d, if op.is_cmp() { 1 } else { t.size as usize }, scratch, out);
        }
        Op::Checked { op, t, u, d, f, a, b }
            if scalar(t) && d.steps.is_empty() && f.steps.is_empty() && overflow(op, t, false).is_some() =>
        {
            let (op, r, k) = operands(op, t, u, &a, &b, scratch, out);
            push_f(overflow(op, t, r).unwrap().1, K { d: d.base, x: f.base, ..k }, out);
        }
        Op::Conv { from, to, d, a } if scalar(from) && scalar(to) && conversion(from, to).is_some() => {
            let a = slot(&a, from.size, scratch, out);
            push_f(conversion(from, to).unwrap(), K { d: dest(&d, scratch), a, ..K::default() }, out);
            store(d, to.size as usize, scratch, out);
        }
        Op::Un { op: Un::Not, t: Num { size: 0, .. }, d, a } => {
            let a = slot(&a, 1, scratch, out);
            push_f(not_bool, K { d: dest(&d, scratch), a, ..K::default() }, out);
            store(d, 1, scratch, out);
        }
        Op::Switch { a, t, cases, other } if cases.len() == 1 && scalar(t) => {
            let (_, r, k) = operands(Bin::Eq, t, t, &a, &Val::c(trunc(cases[0].0, t.size)), scratch, out);
            out.push(Op::FastBr {
                f: compare(Bin::Eq, Num { kind: Kind::U, ..t }, r).unwrap().0,
                k,
                yes: cases[0].1,
                no: other,
            });
        }
        Op::Assert { a, expected, fail } => {
            let a = slot(&a, 1, scratch, out);
            out.push(Op::FastAssert { f: nz, k: K { a, ..K::default() }, expected, fail });
        }
        op => out.push(op),
    }
}

/// Merges a computation and the jump that tests its result, when nothing else reads it.
pub fn fuse<'db>(op: &Op<'db>, next: &Op<'db>, scratch: u32, out: &mut Vec<Op<'db>>) -> bool {
    let is = |d: &Lp, a: &Val| d.steps.is_empty() && matches!(a, Val::P(p) if p == d);
    match (op, next) {
        (Op::Bin { op, t, u, d, a, b }, Op::Switch { a: c, cases, other, .. })
            if op.is_cmp()
                && is(d, c)
                && cases.len() == 1
                && cases[0].0 <= 1
                && scalar(*t)
                && compare(*op, *t, false).is_some() =>
        {
            let (op, r, k) = operands(*op, *t, *u, a, b, scratch, out);
            let (hit, other) = (cases[0].1, *other);
            let (yes, no) = if cases[0].0 == 1 { (hit, other) } else { (other, hit) };
            out.push(Op::FastBr { f: compare(op, *t, r).unwrap().0, k, yes, no });
            true
        }
        (Op::Bin { op, t, u, d, a, b }, Op::Assert { a: c, expected, fail })
            if op.is_cmp() && is(d, c) && scalar(*t) && compare(*op, *t, false).is_some() =>
        {
            let (op, r, k) = operands(*op, *t, *u, a, b, scratch, out);
            out.push(Op::FastAssert { f: compare(op, *t, r).unwrap().0, k, expected: *expected, fail: *fail });
            true
        }
        (Op::Checked { op, t, u, d, f, a, b }, Op::Assert { a: c, expected: false, fail })
            if is(f, c) && scalar(*t) && d.steps.is_empty() && overflow(*op, *t, false).is_some() =>
        {
            let (op, r, k) = operands(*op, *t, *u, a, b, scratch, out);
            out.push(Op::FastOv { f: overflow(op, *t, r).unwrap().0, k: K { d: d.base, ..k }, fail: *fail });
            true
        }
        _ => false,
    }
}
