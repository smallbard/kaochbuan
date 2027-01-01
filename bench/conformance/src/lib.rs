//! Each case returns a trace of 32 u64, compared between native code and interpreted MIR.
#![allow(dead_code, unused_variables, unused_assignments, clippy::all)]
use std::cell::Cell;

pub mod speed;

pub type Out = [u64; 32];

pub struct T {
    n: Cell<usize>,
    v: [Cell<u64>; 32],
}
impl T {
    pub fn new() -> T {
        T { n: Cell::new(0), v: [const { Cell::new(0) }; 32] }
    }
    pub fn p(&self, x: u64) {
        self.v[self.n.get()].set(x);
        self.n.set(self.n.get() + 1);
    }
    pub fn out(&self) -> Out {
        let mut o = [0; 32];
        let mut i = 0;
        while i < 32 {
            o[i] = self.v[i].get();
            i += 1;
        }
        o
    }
}
/// Records its number when it is dropped.
pub struct D<'a>(pub &'a T, pub u64);
/// Digest of many values: the trace keeps only 32 of them.
pub struct H(pub Cell<u64>);
impl H {
    pub fn p(&self, x: u64) {
        self.0.set(self.0.get().wrapping_mul(1_000_003).wrapping_add(x));
    }
}
impl Drop for D<'_> {
    fn drop(&mut self) {
        self.0.p(self.1);
    }
}

macro_rules! cases {
    ($($m:ident { $($name:ident => |$t:ident| $body:block)* })*) => {
        $(pub mod $m {
            use super::*;
            use super::support::*;
            $(pub fn $name() -> Out { let t = T::new(); { let $t = &t; $body } t.out() })*
        })*
        pub const ALL: &[(&str, fn() -> Out)] = &[$($((concat!(stringify!($m), "::", stringify!($name)), $m::$name)),*),*];
    };
}

pub mod support {
    use super::*;
    pub trait Shape {
        fn area(&self) -> u64;
        fn twice(&self) -> u64 {
            self.area() * 2
        }
    }
    pub struct Sq(pub u64);
    pub struct Re(pub u64, pub u64);
    impl Shape for Sq {
        fn area(&self) -> u64 {
            self.0 * self.0
        }
    }
    impl Shape for Re {
        fn area(&self) -> u64 {
            self.0 * self.1
        }
        fn twice(&self) -> u64 {
            7
        }
    }
    pub fn stat<S: Shape>(s: &S) -> u64 {
        s.twice()
    }
    pub fn dynamic(s: &dyn Shape) -> u64 {
        s.twice()
    }
    pub trait Assoc {
        type O: Into<u64>;
        const K: u64;
        fn get(self) -> Self::O;
    }
    impl Assoc for u8 {
        type O = u32;
        const K: u64 = 3;
        fn get(self) -> u32 {
            self as u32 + 1
        }
    }
    impl Assoc for bool {
        type O = u8;
        const K: u64 = 9;
        fn get(self) -> u8 {
            self as u8
        }
    }
    pub fn assoc<A: Assoc>(a: A) -> u64 {
        a.get().into() * A::K
    }
    pub struct M(pub u64);
    impl std::ops::Add for M {
        type Output = M;
        fn add(self, o: M) -> M {
            M(self.0 + o.0)
        }
    }
    impl std::ops::AddAssign<u64> for M {
        fn add_assign(&mut self, o: u64) {
            self.0 += o;
        }
    }
    impl std::ops::Index<usize> for M {
        type Output = u64;
        fn index(&self, i: usize) -> &u64 {
            &self.0
        }
    }
    impl std::ops::Deref for M {
        type Target = u64;
        fn deref(&self) -> &u64 {
            &self.0
        }
    }
    pub fn fails(x: u64) -> Result<u64, u8> {
        if x > 5 { Err(x as u8) } else { Ok(x) }
    }
    pub fn question(t: &T, x: u64) -> Result<u64, u64> {
        let _d = D(t, 90 + x);
        let v = fails(x)?;
        t.p(v);
        Ok(v + 1)
    }
    pub fn early(t: &T, x: u64) -> u64 {
        let a = D(t, 1);
        if x == 0 {
            return 10;
        }
        let b = D(t, 2);
        drop(a);
        if x == 1 {
            return 11;
        }
        let c = D(t, 3);
        12
    }
    pub enum E {
        A,
        B(u32),
        C { x: u8, y: u64 },
    }
    pub fn mk(t: &T, x: u64) -> D<'_> {
        t.p(100 + x);
        D(t, x)
    }
    pub fn val(d: &D<'_>) -> u64 {
        d.1
    }
    pub struct Pair<'a> {
        pub b: D<'a>,
        pub a: D<'a>,
    }
    pub struct Outer<'a> {
        pub t: &'a T,
        pub i: D<'a>,
    }
    impl Drop for Outer<'_> {
        fn drop(&mut self) {
            self.t.p(50);
        }
    }
    #[repr(C)]
    pub struct Rc_ {
        pub a: u8,
        pub b: u32,
        pub c: u16,
    }
    pub struct Rr {
        pub a: u8,
        pub b: u32,
        pub c: u16,
        pub d: u64,
        pub e: u8,
    }
    pub enum Niche {
        X(bool),
        Y,
        Z,
    }
    pub enum Big {
        P(u64, u8),
        Q(u16),
        R(Box<u8>),
    }
    pub fn fib(n: u64) -> u64 {
        if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
    }
    pub fn compose<A, B, C>(f: impl Fn(A) -> B, g: impl Fn(B) -> C) -> impl Fn(A) -> C {
        move |x| g(f(x))
    }
    pub fn boxed(k: u64) -> Box<dyn FnMut(u64) -> u64> {
        let mut s = k;
        Box::new(move |x| {
            s += x;
            s
        })
    }
    pub fn off<A, B>(a: &A, b: &B) -> u64 {
        (b as *const B as usize - a as *const A as usize) as u64
    }
    #[inline(never)]
    pub fn same<X>(x: X) -> X {
        x
    }
    pub trait Pick {
        fn pick(&self) -> u64;
    }
    impl Pick for u64 {
        fn pick(&self) -> u64 {
            1
        }
    }
    impl Pick for &u64 {
        fn pick(&self) -> u64 {
            2
        }
    }
    pub fn caught(f: impl FnOnce()) -> bool {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err()
    }
    pub fn boom(t: &T) {
        if t.n.get() < 1000 {
            panic!("boom");
        }
    }
    pub fn boom_d(t: &T) -> D<'_> {
        boom(t);
        D(t, 99)
    }
    /// Panics while being dropped.
    pub struct Bomb<'a>(pub &'a T, pub u64);
    impl Drop for Bomb<'_> {
        fn drop(&mut self) {
            self.0.p(self.1);
            boom(self.0);
        }
    }
    pub struct Bomb2<'a>(pub &'a T, pub u64, pub bool);
    impl Drop for Bomb2<'_> {
        fn drop(&mut self) {
            self.0.p(self.1);
            if self.2 {
                boom(self.0);
            }
        }
    }
    pub enum Two<'a> {
        Both(D<'a>, D<'a>),
        One(D<'a>),
    }
    pub struct Get<'a>(pub D<'a>);
    impl<'a> Get<'a> {
        pub fn id(self, t: &'a T) -> Get<'a> {
            t.p(60);
            Get(D(t, self.0.1 + 1))
        }
    }
    pub struct Tail<X: ?Sized> {
        pub a: u8,
        pub b: X,
    }
    pub trait Pick8 {
        fn pick8(&self) -> u64;
    }
    impl Pick8 for u8 {
        fn pick8(&self) -> u64 {
            *self as u64
        }
    }
    pub trait Sub_: Shape {
        fn sub(&self) -> u64 {
            self.area() + 1
        }
    }
    impl Sub_ for Sq {}
    #[repr(i8)]
    #[derive(Clone, Copy)]
    pub enum Sig {
        A = -3,
        B,
        C = 7,
    }
    pub use std::{
        future::Future,
        pin::{Pin, pin},
        task::{Context, Poll, Waker},
    };
    /// Suspended `n` times, then returns its second value.
    pub struct Later<V>(pub u32, pub Option<V>);
    impl<V: Unpin> Future for Later<V> {
        type Output = V;
        fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<V> {
            if self.0 == 0 {
                Poll::Ready(self.1.take().unwrap())
            } else {
                self.0 -= 1;
                Poll::Pending
            }
        }
    }
    pub fn later<V: Unpin>(n: u32, v: V) -> Later<V> {
        Later(n, Some(v))
    }
    pub fn step<F: Future + ?Sized>(f: Pin<&mut F>) -> Option<F::Output> {
        match f.poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(v) => Some(v),
            Poll::Pending => None,
        }
    }
    /// Result, and number of calls to `poll`.
    pub fn run<F: Future>(f: F) -> (F::Output, u64) {
        let mut f = pin!(f);
        let mut n = 1;
        loop {
            if let Some(v) = step(f.as_mut()) {
                return (v, n);
            }
            n += 1;
        }
    }
    /// Digest of a separate trace.
    pub fn apart(f: impl FnOnce(&T)) -> u64 {
        let t = T::new();
        f(&t);
        t.out().iter().fold(t.n.get() as u64, |h, x| h.wrapping_mul(1_000_003).wrapping_add(*x))
    }
    /// One value per try: the future is dropped after 0, 1, 2… `poll`, until it completes.
    pub fn abandon(t: &T, f: impl AsyncFn(&T)) {
        for n in 0..32 {
            let mut done = false;
            let h = apart(|t| {
                let mut x = Box::pin(f(t));
                for _ in 0..n {
                    if step(x.as_mut()).is_some() {
                        done = true;
                        break;
                    }
                }
                t.p(777);
                drop(x);
                t.p(778);
            });
            t.p(h);
            if done {
                return;
            }
        }
    }
    pub fn fnv(s: &[u8]) -> u64 {
        let mut h = 0xcbf29ce484222325u64;
        for b in s {
            h ^= *b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }
}

cases! {
    drops {
        reverse_order => |t| { let a = D(t, 1); let b = D(t, 2); let _ = D(t, 3); let _c = D(t, 4); }
        conditional_move => |t| { for i in 0..2 { let a = D(t, 1 + i * 10); if i == 0 { drop(a); } t.p(99); } }
        early_return => |t| { for x in 0..3 { let r = early(t, x); t.p(r); } }
        question_mark => |t| { t.p(question(t, 2).unwrap()); t.p(question(t, 8).unwrap_err()); }
        fields_in_decl_order => |t| { let p = Pair { a: D(t, 1), b: D(t, 2) }; }
        partial_move => |t| { let p = Pair { a: D(t, 1), b: D(t, 2) }; let x = p.a; t.p(9); }
        drop_then_fields => |t| { let o = Outer { t, i: D(t, 1) }; }
        assignment_drops_old => |t| { let mut a = D(t, 1); t.p(9); a = D(t, 2); t.p(8); }
        deferred_init => |t| { let a; let b = D(t, 1); a = D(t, 2); }
        loop_break => |t| { for i in 0..5 { let d = D(t, i); if i == 1 { continue; } if i == 3 { break; } t.p(70); } }
        temp_in_statement => |t| { t.p(val(&mk(t, 1))); t.p(9); }
        temp_extended => |t| { let r = &mk(t, 1); t.p(9); t.p(r.1); }
        match_scrutinee_temp => |t| { match val(&mk(t, 1)) { 1 => t.p(9), _ => t.p(8) } t.p(7); }
        if_let_scope_2024 => |t| { if let Some(2) = Some(val(&mk(t, 1))) { t.p(9) } else { t.p(8) } }
        tail_temp_2024 => |t| { let v = { let l = D(t, 5); val(&mk(t, 1)) }; t.p(v); }
        array_elements => |t| { let a = [D(t, 1), D(t, 2), D(t, 3)]; }
        tuple_destructure => |t| { let (a, _) = (D(t, 1), D(t, 2)); t.p(9); }
        closure_capture => |t| { let d = D(t, 1); let f = move || d.1; t.p(f()); t.p(9); drop(f); t.p(8); }
        fn_once_consumes => |t| { let d = D(t, 1); let f = move || { let e = d; t.p(9); }; f(); t.p(8); }
        args_dropped => |t| { fn f(a: D, _: D, c: D) { a.0.p(9); } f(D(t, 1), D(t, 2), D(t, 3)); }
        option_take_replace => |t| { let mut o = Some(D(t, 1)); let x = o.take(); t.p(9); o = Some(D(t, 2)); drop(x); }
        mem_forget => |t| { std::mem::forget(D(t, 1)); let m = std::mem::ManuallyDrop::new(D(t, 2)); t.p(9); }
        boxed_dyn => |t| { trait Tr {} impl Tr for D<'_> {} let b: Box<dyn Tr + '_> = Box::new(D(t, 1)); t.p(9); }
        box_move_out => |t| { let b = Box::new(D(t, 1)); let d = *b; t.p(9); }
        shadowing => |t| { let a = D(t, 1); let a = D(t, 2); t.p(9); }
        struct_update => |t| { let p = Pair { a: D(t, 1), b: D(t, 2) }; let q = Pair { a: D(t, 3), ..p }; t.p(9); }
        match_binding_move => |t| { let o = Some(D(t, 1)); match o { Some(d) if d.1 == 2 => t.p(7), Some(d) => t.p(9), None => {} } t.p(8); }
        let_else => |t| { let o: Option<D> = None; let Some(x) = o else { let e = D(t, 4); t.p(9); return t.out(); }; }
        lazy_boolean => |t| { let b = val(&mk(t, 1)) == 1 && val(&mk(t, 2)) == 3 || val(&mk(t, 4)) == 4; t.p(b as u64); }
    }
    ints {
        wrapping => |t| { t.p(250u8.wrapping_add(10) as u64); t.p((-128i8).wrapping_neg() as u64); t.p(i32::MIN.wrapping_abs() as u64); t.p(u64::MAX.wrapping_mul(3)); }
        casts => |t| { t.p(-1i8 as u8 as u64); t.p(-1i8 as u64); t.p(300i32 as u8 as u64); t.p(3.99f64 as u64); t.p(-5.0f32 as u8 as u64); t.p(f64::NAN as i32 as u64); t.p(1e20f64 as i32 as u64); t.p('é' as u64); t.p(true as u64); t.p(u64::MAX as f32 as u64); }
        shifts => |t| { t.p((-16i32 >> 2) as u64); t.p(0x80u8 as u64 >> 3); t.p((1u32 << 31) as u64); t.p(1u32.rotate_left(33) as u64); }
        checked => |t| { t.p(200u8.checked_add(100).is_none() as u64); let (v, o) = i32::MAX.overflowing_add(1); t.p(v as u64); t.p(o as u64); t.p(200u8.saturating_add(100) as u64); t.p((-7i32 / 2) as u64); t.p((-7i32 % 3) as u64); t.p((-7i32).rem_euclid(3) as u64); }
        bits => |t| { t.p(40u32.leading_zeros() as u64); t.p(40u32.trailing_zeros() as u64); t.p(255u16.count_ones() as u64); t.p(0x1234u16.swap_bytes() as u64); t.p(u32::from_le_bytes([1, 2, 3, 4]) as u64); }
        wide => |t| { let x = u128::MAX / 7; t.p(x as u64); t.p((x >> 64) as u64); t.p((-5i128 % 3) as u64); }
        floats => |t| { t.p((0.1f64 + 0.2).to_bits()); t.p((2.0f64).sqrt().to_bits()); t.p((1.0f32 / 3.0).to_bits() as u64); t.p((f64::NAN < 1.0) as u64); t.p((7.5f64 % 2.0).to_bits()); t.p((-0.0f64).to_bits()); t.p(2.5f64.round() as u64); t.p(1.5f64.max(2.5).to_bits()); }
        eval_order => |t| { let mut i = 1u64; let a = [{ i += 1; i }, { i *= 5; i }, i]; for x in a { t.p(x); } let mut v = [0u64; 3]; let mut k = 0; v[{ k += 1; k }] += { k += 1; k as u64 }; for x in v { t.p(x); } }
    }
    patterns {
        enums => |t| { for e in [E::A, E::B(4), E::C { x: 1, y: 2 }, E::B(50)] { t.p(match e { E::A => 0, E::B(n @ 1..=9) => n as u64, E::B(_) => 77, E::C { y, .. } => y + 10 }); } }
        slices => |t| { for s in [&[][..], &[1u64], &[1, 2], &[1, 2, 3, 4]] { t.p(match s { [] => 0, [x] => *x, [a, .., b] if a + b > 3 => 40 + b, [a, rest @ ..] => 60 + rest.len() as u64 }); } }
        bindings => |t| { let mut p = (1u64, Some(5u64)); if let (ref mut a, Some(b)) = p { *a += b; } t.p(p.0); match &mut p { (a, Some(b)) => { *b += *a; } _ => {} } t.p(p.1.unwrap()); }
        or_and_consts => |t| { const K: u64 = 4; for x in [1u64, 4, 8, 100] { t.p(match x { 1 | 2 => 1, K => 2, 5..10 => 3, _ => 4 }); } }
        strings => |t| { for s in ["a", "bc", ""] { t.p(match s { "a" => 1, "bc" => 2, _ => 3 }); } t.p(match b"xy" { b"xy" => 5, _ => 6 }); }
        nested_guards => |t| {
            fn f(v: u64, o: Option<u64>) -> u64 { match v { n if matches!(o, Some(b) if b > 0) && n > 3 => n, n if let Some(x) = o && matches!(x, y if y > n) => x + n, _ => 0 } }
            t.p(f(10, Some(1))); t.p(f(2, Some(1))); t.p(f(2, Some(5))); t.p(f(10, None));
        }
        block_constants => |t| {
            const K: u64 = 1;
            fn siblings(x: u64) -> u64 { let a = { const Z: u64 = 5; matches!(x, Z) }; let b = { const Z: u64 = 6; matches!(x, Z) }; a as u64 * 10 + b as u64 }
            fn hides(x: u64) -> u64 { let r = { const K: u64 = 2; match x { K => 1, _ => 0 } }; r * 10 + matches!(x, K) as u64 }
            fn bound(x: u64) -> u64 { const K: u64 = 3; let K = x else { return 7 }; if let K | 9 = x { 8 } else { 0 } }
            for x in [1, 2, 3, 5, 6] { t.p(siblings(x)); t.p(hides(x)); t.p(bound(x)); }
        }
        let_chains => |t| { let o = Some(3u64); if let Some(x) = o && x > 2 && let Some(y) = o.map(|v| v * 2) { t.p(x + y); } }
        labelled => |t| { let r = 'o: loop { let mut i = 0u64; loop { i += 1; if i == 7 { break 'o i * 2; } } }; t.p(r); t.p('b: { if r == 14 { break 'b 1; } 2 }); }
        nested_refs => |t| { let v = &&Some(&5u64); if let Some(x) = v { t.p(**x); } }
    }
    traits {
        dispatch => |t| { t.p(stat(&Sq(3))); t.p(stat(&Re(2, 3))); t.p(dynamic(&Sq(3))); t.p(dynamic(&Re(2, 3))); let v: [&dyn Shape; 2] = [&Sq(2), &Re(1, 5)]; for s in v { t.p(s.area()); } }
        associated => |t| { t.p(assoc(4u8)); t.p(assoc(true)); }
        operators => |t| { let mut m = M(1) + M(2); m += 4; t.p(m[0]); t.p(*m); t.p(m.pow(2)); }
        autoref_choice => |t| { let x = 5u64; let r = &x; t.p(x.pick()); t.p(r.pick()); t.p((&r).pick()); }
        inferred_target => |t| { let a: u64 = 5u8.into(); let b: u32 = "42".parse().unwrap(); let c = u16::try_from(70000u32).is_err(); t.p(a); t.p(b as u64); t.p(c as u64); }
        derives => |t| { #[derive(Clone, Copy, PartialEq, PartialOrd, Eq, Ord, Default, Hash)] struct P { a: u8, b: i32 } let p = P { a: 1, b: -2 }; let q = P { b: 3, ..p }; t.p((p < q) as u64); t.p((p.clone() == p) as u64); t.p(p.cmp(&q) as i8 as u64); t.p(P::default().b as u64); }
        const_generics => |t| { fn n<const N: usize>(a: [u64; N]) -> u64 { a.iter().sum::<u64>() + N as u64 } t.p(n([1, 2, 3])); t.p(n([0; 9])); }
        any_downcast => |t| { let b: Box<dyn std::any::Any> = Box::new(5u32); t.p(b.downcast_ref::<u32>().is_some() as u64); t.p(b.is::<u64>() as u64); }
    }
    closures {
        captures => |t| { let mut n = 0u64; let mut inc = |k| { n += k; n }; t.p(inc(2)); t.p(inc(3)); t.p(n); }
        composed => |t| { let f = compose(|x: u64| x + 1, |y| y * 10); t.p(f(4)); }
        boxed_state => |t| { let mut f = boxed(10); t.p(f(1)); t.p(f(2)); }
        fn_pointers => |t| { let fs: [fn(u64) -> u64; 2] = [fib, |x| x + 100]; for f in fs { t.p(f(10)); } }
        disjoint_fields => |t| { let mut p = (1u64, 2u64); let mut f = || p.0 += 10; let b = &p.1; f(); t.p(*b); t.p(p.0); }
    }
    layout {
        sizes => |t| { use std::mem::{size_of as s, align_of as a}; t.p(s::<Rc_>() as u64); t.p(s::<Rr>() as u64); t.p(a::<Rr>() as u64); t.p(s::<Niche>() as u64); t.p(s::<Option<Niche>>() as u64); t.p(s::<Big>() as u64); t.p(s::<Option<Box<u8>>>() as u64); t.p(s::<Option<&str>>() as u64); t.p(s::<Option<u32>>() as u64); t.p(s::<Option<char>>() as u64); t.p(s::<Option<Option<bool>>>() as u64); t.p(s::<Result<u8, String>>() as u64); t.p(s::<(u8, u32, u8)>() as u64); t.p(s::<Option<Vec<u8>>>() as u64); }
        offsets => |t| { let r = Rr { a: 0, b: 0, c: 0, d: 0, e: 0 }; t.p(off(&r, &r.a)); t.p(off(&r, &r.b)); t.p(off(&r, &r.c)); t.p(off(&r, &r.d)); t.p(off(&r, &r.e)); let u = (1u8, 2u32, 3u8, 4u16); t.p(off(&u, &u.0)); t.p(off(&u, &u.1)); t.p(off(&u, &u.2)); t.p(off(&u, &u.3)); }
        niche_bits => |t| { unsafe { t.p(std::mem::transmute::<Niche, u8>(Niche::X(true)) as u64); t.p(std::mem::transmute::<Niche, u8>(Niche::Y) as u64); t.p(std::mem::transmute::<Niche, u8>(Niche::Z) as u64); t.p(std::mem::transmute::<Option<char>, u32>(None) as u64); t.p(std::mem::transmute::<Option<std::num::NonZeroU8>, u8>(None) as u64); } }
        raw_pointers => |t| { let mut a = [1u32, 2, 3]; let p = a.as_mut_ptr(); unsafe { *p.add(1) = 9; t.p(*p.add(1) as u64); t.p(p.add(2).offset_from(p) as u64); let b = std::slice::from_raw_parts(p as *const u8, 12); t.p(b[4] as u64); } }
        unions => |t| { union U { f: f32, i: u32 } let u = U { f: 1.0 }; t.p(unsafe { u.i } as u64); }
    }
    std_lib {
        vec_drops => |t| { let mut v = vec![D(t, 1), D(t, 2), D(t, 3)]; v.remove(0); t.p(9); v.push(D(t, 4)); v.truncate(1); t.p(8); }
        vec_sort => |t| { let mut v = vec![5u64, 3, 9, 1]; v.sort(); for x in &v { t.p(*x); } v.sort_by(|a, b| b.cmp(a)); t.p(v[0]); v.dedup(); v.retain(|x| x % 3 == 0); t.p(v.len() as u64); }
        iterators => |t| { t.p((1..=10u64).filter(|x| x % 2 == 0).map(|x| x * x).sum()); let v: Vec<u64> = [3u64, 4].iter().zip(5..).map(|(a, b)| a * b).collect(); for x in v { t.p(x); } t.p([1u64, 2, 3, 4].chunks(3).count() as u64); t.p((0..5u64).rev().step_by(2).fold(0, |a, x| a * 10 + x)); }
        strings => |t| { let s = String::from("héllo") + " wörld"; t.p(s.len() as u64); t.p(s.chars().count() as u64); t.p(fnv(s.to_uppercase().as_bytes())); t.p(s.split(' ').map(|p| p.len() as u64).sum()); t.p(s.find("wö").unwrap() as u64); t.p(fnv(s.replace("l", "LL").as_bytes())); }
        formatting => |t| { t.p(fnv(format!("{:>5}|{:<4}|{:04x}|{:?}", 42, "ab", 255, Some("x")).as_bytes())); t.p(fnv(format!("{:.3} {}", 3.14159, 0.1 + 0.2).as_bytes())); }
        rc_refcell => |t| { use std::{cell::RefCell, rc::Rc}; let r = Rc::new(RefCell::new(D(t, 1))); let s = r.clone(); s.borrow_mut().1 = 6; t.p(Rc::strong_count(&r) as u64); drop(r); t.p(9); drop(s); }
        btree => |t| { let mut m = std::collections::BTreeMap::new(); for i in [5u64, 1, 9, 3] { m.insert(i, i * i); } *m.entry(5).or_insert(0) += 1; for (k, v) in &m { t.p(k * 1000 + v); } }
        hashmap => |t| { let mut m = std::collections::HashMap::new(); for i in 0..20u64 { *m.entry(i % 7).or_insert(0u64) += i; } t.p(m[&3]); t.p(m.len() as u64); t.p(m.values().sum()); }
        hash_fixed => |t| { use std::hash::*; for k in 0..20u64 { let mut h = std::hash::DefaultHasher::new(); (k * 77, "ab", k as u8).hash(&mut h); t.p(h.finish()); } }
        hashmap_fixed => |t| { use std::{collections::HashMap, hash::*}; type M = HashMap<u64, u64, BuildHasherDefault<DefaultHasher>>; for s in 0..30u64 { let mut m = M::default(); for i in 0..20 { *m.entry(i % 7 + s * 1000).or_insert(0) += i; } t.p(m.values().sum::<u64>() * 100 + m.len() as u64); } }
        hashmap_grow => |t| { use std::{collections::HashMap, hash::*}; let mut m: HashMap<u64, u64, BuildHasherDefault<DefaultHasher>> = Default::default(); for i in 0..300 { m.insert(i * 13, i); } for i in 0..300 { if i % 3 != 0 { m.remove(&(i * 13)); } } t.p(m.len() as u64); for i in 0..200 { m.insert(i, i); } t.p(m.len() as u64); t.p(m.iter().map(|(k, v)| k * 31 + v).sum()); t.p(m.keys().fold(7, |a, k| a * 31 % 1_000_003 + k)); }
        hashmap_strings => |t| { let mut m = std::collections::HashMap::new(); for w in "the wind is rising we must try to live the wind the".split(' ') { *m.entry(w.to_string()).or_insert(0u64) += 1; } let mut v: Vec<_> = m.into_iter().collect(); v.sort(); for (w, n) in v { t.p(fnv(w.as_bytes()) ^ n); } }
        threads_shared => |t| { use std::sync::{*, atomic::*}; let n = Arc::new(AtomicU64::new(0)); let m = Arc::new(Mutex::new(vec![])); let hs: Vec<_> = (0..4u64).map(|i| { let (n, m) = (n.clone(), m.clone()); std::thread::spawn(move || { for k in 0..200 { n.fetch_add(k, Ordering::Relaxed); } m.lock().unwrap().push(i); i * 10 }) }).collect(); let s: u64 = hs.into_iter().map(|h| h.join().unwrap()).sum(); t.p(s); t.p(n.load(Ordering::SeqCst)); let mut v = m.lock().unwrap().clone(); v.sort(); for x in v { t.p(x); } }
        threads_contention => |t| { use std::sync::{*, atomic::*}; static RUNS: AtomicU8 = AtomicU8::new(0); static LIST: LazyLock<Vec<u64>> = LazyLock::new(|| { RUNS.fetch_add(1, Ordering::SeqCst); (0..50).collect() }); let (c, m, rw, cv) = (AtomicU64::new(0), Mutex::new([0u64; 4]), RwLock::new(vec![0u64; 3]), (Mutex::new(0u32), Condvar::new())); let (x, y, both) = (AtomicU32::new(0), AtomicU32::new(0), AtomicU32::new(0)); std::thread::scope(|s| { for i in 0..6u64 { let (c, m, rw, cv) = (&c, &m, &rw, &cv); s.spawn(move || { for k in 0..500 { c.fetch_add(k, Ordering::Relaxed); m.lock().unwrap()[k as usize % 4] += i + LIST[7]; if k % 50 == 0 { for v in rw.write().unwrap().iter_mut() { *v += 1; } } else { let g = rw.read().unwrap(); assert!(g[0] == g[1] && g[1] == g[2]); } } *cv.0.lock().unwrap() += 1; cv.1.notify_all(); }); } let mut g = cv.0.lock().unwrap(); while *g < 6 { g = cv.1.wait(g).unwrap(); } }); for _ in 0..200 { let b = Barrier::new(2); x.store(0, Ordering::SeqCst); y.store(0, Ordering::SeqCst); let (r1, r2) = std::thread::scope(|s| { let h = s.spawn(|| { b.wait(); x.store(1, Ordering::SeqCst); y.load(Ordering::SeqCst) }); b.wait(); y.store(1, Ordering::SeqCst); let r = x.load(Ordering::SeqCst); (r, h.join().unwrap()) }); if r1 == 0 && r2 == 0 { both.fetch_add(1, Ordering::Relaxed); } } t.p(c.into_inner()); for v in m.into_inner().unwrap() { t.p(v); } t.p(rw.into_inner().unwrap()[2]); t.p(RUNS.load(Ordering::SeqCst) as u64); t.p(both.into_inner() as u64); }
        threads_spin => |t| { use std::sync::atomic::*; let f = AtomicBool::new(false); let mut x = 1u64; std::thread::scope(|s| { s.spawn(|| { while !f.load(Ordering::Acquire) {} x += 4; }); f.store(true, Ordering::Release); }); t.p(x); }
        threads_channel => |t| { let (tx, rx) = std::sync::mpsc::channel(); for i in 0..3u64 { let tx = tx.clone(); std::thread::spawn(move || tx.send(i * i).unwrap()); } drop(tx); let mut v: Vec<u64> = rx.iter().collect(); v.sort(); for x in v { t.p(x); } }
        threads_panic => |t| { let r = std::thread::spawn(|| -> u64 { panic!("lost") }).join(); t.p((*r.unwrap_err().downcast_ref::<&str>().unwrap() == "lost") as u64); }
        thread_locals => |t| { thread_local! { static N: std::cell::Cell<u64> = const { std::cell::Cell::new(3) }; static S: std::cell::RefCell<Vec<u64>> = std::cell::RefCell::new(vec![1]); } N.set(8); S.with_borrow_mut(|v| *v = vec![1, 2]); let r = std::thread::spawn(|| { S.with_borrow_mut(|v| v.push(9)); (N.get(), S.with_borrow(|v| v.len() as u64)) }).join().unwrap(); t.p(r.0); t.p(r.1); t.p(N.get()); t.p(S.with_borrow(|v| v.len() as u64)); }
        debug_derive => |t| { #[derive(Debug, Default, Clone)] struct P { x: u32, name: String, o: Option<(i8, char)> } #[derive(Debug, Default)] enum E { A(P), B { v: Vec<u8> }, #[default] C } let p = P { x: 3, name: "é\n".into(), o: Some((-1, 'z')) }; t.p(fnv(format!("{p:?} {p:#?}").as_bytes())); t.p(fnv(format!("{:?} {:?} {:?}", E::A(P::default()), E::B { v: vec![1, 2] }, E::default()).as_bytes())); }
        format_temps => |t| { let s = format!("{:?}|{}", vec![1u8, 2], { let d = D(t, 1); d.1 }); t.p(fnv(s.as_bytes())); fn f(a: std::fmt::Arguments) -> u64 { fnv(a.to_string().as_bytes()) } t.p(f(format_args!("{:?} {:>3}", vec![D(t, 2).1, 3], String::from("x").as_str()))); let a = format_args!("{}{}", 1, String::from("end")); t.p(f(a)); }
        static_temps => |t| { use std::sync::{Mutex, atomic::*}; struct Tags { n: [u8; 0], tags: [u8; 8] } const TAGS: Tags = Tags { n: [], tags: [7; 8] }; fn empty() -> &'static [u8; 8] { &TAGS.tags } static M: Mutex<Vec<u64>> = Mutex::new(Vec::new()); static A: AtomicU64 = AtomicU64::new(4); const fn double(x: u64) -> [u64; 2] { [x, x * 2] } static R: &[&[u64; 2]] = &[&double(4), &double(5)]; let a = empty(); fn stack(n: u64) -> u64 { let v = [n; 20]; v.iter().sum() } t.p(stack(3)); t.p(fnv(a)); M.lock().unwrap().push(5); t.p(M.lock().unwrap().len().min(1) as u64); A.store(9, Ordering::Relaxed); t.p(stack(4)); t.p(A.load(Ordering::Relaxed)); t.p(R[0][1] * 100 + R[1][1]); let s: &'static i32 = &(3 + 4 * 2); t.p(*s as u64); }
        threads_statics => |t| { const fn table() -> [u64; 4096] { let mut a = [0; 4096]; let mut i = 0; while i < 4096 { a[i] = (i as u64).wrapping_mul(0x9E37) ^ 7; i += 1; } a } static LARGE: [u64; 4096] = table(); static REF: &[u64; 4096] = &LARGE; let v: Vec<_> = (0..8).map(|k| std::thread::spawn(move || { let mut n = 0u64; for i in 0..2000 * k { n = n.wrapping_add(i ^ 3); } std::hint::black_box(n); REF.iter().fold(0u64, |a, x| a.wrapping_add(*x)) })).collect(); for h in v { t.p(h.join().unwrap()); } }
        files => |t| { use std::io::{Read, Write}; let p = std::env::temp_dir().join(format!("kao-{}", std::process::id())); std::fs::File::create(&p).unwrap().write_all(b"one\ntwo\n").unwrap(); let mut s = String::new(); std::fs::File::open(&p).unwrap().read_to_string(&mut s).unwrap(); t.p(fnv(s.as_bytes())); t.p(std::fs::metadata(&p).unwrap().len()); std::fs::remove_file(&p).unwrap(); t.p(std::fs::read(&p).is_err() as u64); }
        time_env => |t| { let i = std::time::Instant::now(); t.p((i.elapsed().as_secs() < 5) as u64); t.p(std::env::var("KAO_ABSENT").is_err() as u64); t.p((std::time::SystemTime::now() > std::time::UNIX_EPOCH) as u64); }
        mutex_arc => |t| { let m = std::sync::Arc::new(std::sync::Mutex::new(4u64)); *m.lock().unwrap() += 1; t.p(*m.lock().unwrap()); }
        threads => |t| { let h = std::thread::spawn(|| 5u64); t.p(h.join().unwrap()); }
        catch_unwind => |t| { let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = D(t, 1); if t.n.get() == 0 { panic!("x"); } })); t.p(r.is_err() as u64); }
        recursion_200 => |t| { fn r(n: u64) -> u64 { if n == 0 { 0 } else { 1 + r(n - 1) } } t.p(r(200)); }
        fib_20 => |t| { t.p(fib(20)); }
    }
    panics {
        add_overflow => |t| { let x = same(255u8); t.p((x + 1) as u64); }
        out_of_bounds => |t| { let i = same(3); t.p([1u64, 2, 3][i]); }
        div_zero => |t| { let i = same(0u64); t.p(4 / i); }
        unwrap_none => |t| { t.p(None::<u64>.unwrap()); }
        shift_overflow => |t| { let i = same(32u32); t.p((1u32 << i) as u64); }
        refcell => |t| { let c = std::cell::RefCell::new(1u64); let a = c.borrow_mut(); t.p(*c.borrow()); }
    }
    crates_io {
        itoa => |t| { let mut b = ::itoa::Buffer::new(); t.p(fnv(b.format(-1234567i64).as_bytes())); }
        smallvec => |t| { let mut v: ::smallvec::SmallVec<[u64; 2]> = ::smallvec::SmallVec::new(); for i in 0..5 { v.push(i); } t.p(v.spilled() as u64); t.p(v.iter().sum()); }
        memchr => |t| { t.p(::memchr::memchr(b'z', b"abcdefghijklmnopqrstuvwxyz0123456789").unwrap() as u64); t.p(::memchr::memmem::find(b"hello world", b"wor").unwrap() as u64); }
        globset => |t| { let g = ::globset::Glob::new("*.{rs,toml}").unwrap().compile_matcher(); t.p(g.is_match("main.rs") as u64); t.p(g.is_match("main.c") as u64); }
    }
    // Written after the first complete version of the VM, to check that it is not tuned to the rest.
    unwind {
        order => |t| { caught(|| { let a = D(t, 1); let b = D(t, 2); { let c = D(t, 3); } if t.n.get() == 1 { panic!("x"); } t.p(99); }); t.p(9); }
        args => |t| { fn f(a: D, b: D) {} caught(|| f(D(t, 1), { let k = D(t, 2); boom(t); k })); t.p(9); }
        array => |t| { caught(|| { let a = [D(t, 1), D(t, 2), boom_d(t)]; }); t.p(9); }
        fields => |t| { caught(|| { let p = Pair { b: D(t, 1), a: boom_d(t) }; }); t.p(9); }
        moved_before => |t| { caught(|| { let a = D(t, 1); let b = D(t, 2); drop(a); boom(t); }); t.p(9); }
        in_drop => |t| { caught(|| { let a = D(t, 1); let b = (D(t, 2), Bomb(t, 3), D(t, 4)); let c = D(t, 5); }); t.p(9); }
        assign => |t| { caught(|| { let k = D(t, 7); let mut b = Bomb2(t, 1, true); b = Bomb2(t, 2, false); t.p(99); }); t.p(9); }
        nested => |t| { let r = caught(|| { let a = D(t, 1); let s = caught(|| { let b = D(t, 2); boom(t); }); t.p(s as u64); boom(t); }); t.p(r as u64); }
        callee => |t| { fn g(t: &T, n: u64) { let d = D(t, n); if n == 3 { boom(t); } g(t, n + 1); } caught(|| g(t, 0)); t.p(9); }
        closure => |t| { let d = D(t, 1); let f = move || { let k = D(d.0, 2); boom(d.0); }; caught(f); t.p(9); }
        array_drop => |t| { caught(|| { let a = [Bomb2(t, 1, false), Bomb2(t, 2, true), Bomb2(t, 3, false)]; }); t.p(9); }
        overflow => |t| { caught(|| { let d = D(t, 1); let x = same(i32::MIN); t.p((x / same(-1)) as u64); }); caught(|| { t.p(-same(i8::MIN) as u64); }); caught(|| { t.p((same(1i64) >> same(-1i32)) as u64); }); caught(|| { let mut x = same(200u8); x += 100; t.p(x as u64); }); t.p(9); }
    }
    calls {
        location_beside_patterns => |t| {
            #[track_caller] fn one((a, b): (u8, u8)) -> [u64; 3] { [a as u64, b as u64, std::panic::Location::caller().line() as u64] }
            #[track_caller] fn two(&[a, ref s @ ..]: &[u64; 3], (n, u): (String, u16)) -> [u64; 4] { [a, s.len() as u64, n.len() as u64 + u as u64, std::panic::Location::caller().line() as u64] }
            #[track_caller] fn three(x: u8, y: u8) -> [u64; 3] { one((x, y)) }
            for x in one((1, 2)).into_iter().chain(two(&[3, 4, 5], ("abc".into(), 6))).chain(three(7, 8)) { t.p(x); }
        }
        patterns_in_closures => |t| {
            let f = |(a, b): (u8, u8)| a as u64 * 10 + b as u64;
            let mut n = 0; let mut g = |&[a, b, c]: &[u8; 3], (d, e): (bool, u16)| { n += 1; a as u64 + b as u64 + c as u64 + d as u64 + e as u64 + n };
            t.p(f((1, 2))); t.p(g(&[1, 2, 3], (true, 4))); t.p(g(&[5, 6, 7], (false, 8)));
            t.p([(1u8, 2u8), (3, 4)].iter().map(|&(a, b)| f((b, a))).sum());
            let d = D(t, 30); let h = move |(a, _): (D, D)| { let _d = d; t.p(a.1); }; h((D(t, 31), D(t, 32))); t.p(33);
        }
        unwind_with_patterns => |t| {
            fn f<'a>((a, _): (D<'a>, D<'a>), Pair { b, .. }: Pair<'a>, stop: bool) { let c = a; if stop { std::panic::resume_unwind(Box::new(1u8)); } b.0.p(9); }
            for stop in [false, true] { let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f((D(t, 1), D(t, 2)), Pair { a: D(t, 3), b: D(t, 4) }, stop))); t.p(r.is_err() as u64 + 50); }
        }
        deep => |t| { fn r(n: u64, a: u8, k: [u64; 3]) -> (u8, u64) { if n == 0 { return (a, k[1]); } let x = r(n - 1, a.wrapping_add(3), [k[1], k[2], k[0] ^ n]); (x.0 ^ 1, x.1.wrapping_mul(31).wrapping_add(n)) } for n in [10, 5_000, 15_000] { let x = r(n, 7, [1, 2, 3]); t.p(x.0 as u64); t.p(x.1); } }
        unwind_deep => |t| { fn r<'a>(t: &'a T, n: u64) -> D<'a> { let d = D(t, n); if n == 0 { boom(t); } let x = r(t, n - 1); D(t, x.1 + d.1) } for k in 0..3 { t.p(caught(|| { r(t, 5 + k); }) as u64); } }
        unwind_middle => |t| { fn r(t: &T, n: u64) -> u64 { let _d = D(t, n); if n == 0 { return 1; } if n % 3 == 0 { let mut v = 0; let c = caught(|| { v = r(t, n - 1); if n == 6 { boom(t); } }); return v * 2 + c as u64; } r(t, n - 1) + 1 } for _ in 0..2 { t.p(r(t, 10)); } }
        many_targets => |t| { trait Q { fn q(&self, x: u64) -> u64; } struct A<const N: u64>(u64); impl<const N: u64> Q for A<N> { fn q(&self, x: u64) -> u64 { x.wrapping_mul(N) ^ self.0 } } let v: [Box<dyn Q>; 7] = [Box::new(A::<1>(1)), Box::new(A::<2>(2)), Box::new(A::<3>(3)), Box::new(A::<5>(4)), Box::new(A::<7>(5)), Box::new(A::<11>(6)), Box::new(A::<13>(7))]; let mut s = 1; for i in 0..3000 { s = v[i * i % 7].q(s) + 1; } t.p(s); }
        drop_dyn => |t| { let mut v: Vec<Box<dyn std::any::Any>> = vec![]; for i in 0..50u64 { v.push(Box::new(i)); v.push(Box::new(vec![i; 3])); v.push(Box::new(String::from("x"))); } t.p(v.iter().filter(|x| x.is::<u64>()).count() as u64); drop(v); fn f(t: &T, i: u64) -> Box<dyn Drop2 + '_> { if i % 2 == 0 { Box::new(D(t, i)) } else { Box::new(i) } } trait Drop2 {} impl Drop2 for D<'_> {} impl Drop2 for u64 {} for i in 0..9 { let _a = f(t, i); } }
        big_values => |t| { #[derive(Clone, Copy)] struct G { a: [u64; 12], b: u8, c: u16 } #[inline(never)] fn g(n: u32, mut x: G, y: u8, z: (u16, u8)) -> G { if n == 0 { return x; } x.a[n as usize % 12] ^= x.b as u64 * z.0 as u64; x.b = x.b.wrapping_add(y); x.c ^= z.1 as u16; g(n - 1, x, y ^ 1, (z.0 + 1, z.1.wrapping_mul(3))) } let mut v = vec![G { a: [1; 12], b: 2, c: 3 }; 3]; for i in 0..3 { let k = v[i]; v[(i + 1) % 3] = g(40 + i as u32, k, 5, (9, 7)); } for x in &v { t.p(x.a.iter().fold(0u64, |a, b| a.wrapping_mul(31).wrapping_add(*b))); t.p(x.b as u64); t.p(x.c as u64); } }
        pointers => |t| { fn a(x: u64) -> u64 { x + 1 } fn b(x: u64) -> u64 { x * 3 } fn c(x: u64) -> u64 { if x > 50 { x - 50 } else { x } } let f: [fn(u64) -> u64; 3] = [a, b, c]; let mut s = 1u64; for i in 0..2000 { s = f[i % 3](s) % 1000; } t.p(s); let mut g: Vec<Box<dyn FnOnce(u64) -> u64>> = vec![]; for i in 0..20u64 { let v = vec![i; 2]; g.push(Box::new(move |x| x + v[1])); } for h in g { s = h(s); } t.p(s); }
        mutual => |t| { fn even(n: u64) -> bool { n == 0 || odd(n - 1) } fn odd(n: u64) -> bool { n != 0 && even(n - 1) } for i in 0..30 { t.p(even(i * 7) as u64); } }
        overflow_inside => |t| { fn f(n: u8) -> u8 { if n > 200 { n + std::hint::black_box(100) } else { f(n + 1) } } for i in 0..5 { t.p(caught(|| { t.p(f(180 + i) as u64); }) as u64); } }
        in_threads => |t| { let v: Vec<_> = (0..8u64).map(|i| std::thread::spawn(move || { let mut s = 0; for k in 0..6 { s += fib(12 + (i + k) % 4); let r = std::panic::catch_unwind(|| { fn p(n: u64) -> u64 { let b = Box::new(n); if n == 0 { panic!("bottom") } p(n - 1) + *b } p(20 + i) }); s += r.is_err() as u64; } s })).collect(); for h in v { t.p(h.join().unwrap()); } }
    }
    moves {
        array_pattern => |t| { let a = [D(t, 1), D(t, 2), D(t, 3)]; let [x, _, z] = a; t.p(9); drop(z); t.p(8); }
        enum_part => |t| { let e = Two::Both(D(t, 1), D(t, 2)); if let Two::Both(a, _) = e { t.p(9); } t.p(8); }
        enum_part_live => |t| { let e = Two::Both(D(t, 1), D(t, 2)); match e { Two::Both(_, b) => t.p(b.1), Two::One(a) => t.p(a.1) } t.p(8); }
        nested_field => |t| { let o = (Pair { a: D(t, 1), b: D(t, 2) }, D(t, 3)); let x = o.0.b; t.p(9); let y = o.1; t.p(8); }
        refill => |t| { let mut p = Pair { a: D(t, 1), b: D(t, 2) }; drop(p.a); t.p(9); p.a = D(t, 3); t.p(8); }
        in_loop => |t| { let mut o = None; for i in 0..4 { let d = D(t, i); if i % 2 == 0 { o = Some(d); } t.p(70 + i); } t.p(9); }
        swap => |t| { let mut a = D(t, 1); let mut b = D(t, 2); std::mem::swap(&mut a, &mut b); t.p(a.1); let c = std::mem::replace(&mut a, D(t, 3)); t.p(9); }
        cell_take => |t| { let c = Cell::new(Some(D(t, 1))); let x = c.take(); t.p(9); c.set(Some(D(t, 2))); drop(x); t.p(8); c.set(None); t.p(7); }
        manual => |t| { let mut m = std::mem::ManuallyDrop::new(D(t, 1)); t.p(m.1); unsafe { std::mem::ManuallyDrop::drop(&mut m); } t.p(9); }
        destructure_assign => |t| { let (mut a, mut b) = (D(t, 1), D(t, 2)); (a, b) = (D(t, 3), D(t, 4)); t.p(9); [a, _] = [D(t, 5), D(t, 6)]; t.p(8); }
        break_value => |t| { let r = loop { let a = D(t, 1); let b = D(t, 2); break match a.1 { 1 => { let c = D(t, 3); b } _ => a }; }; t.p(9); }
        closure_part => |t| { let p = Pair { a: D(t, 1), b: D(t, 2) }; let f = move || { let x = &p.a; t.p(x.1); }; f(); t.p(9); drop(f); t.p(8); }
        fn_mut_ref => |t| { fn twice(mut f: impl FnMut(u64)) { f(1); f(2); } let mut s = 0; let mut g = |x| { s += x; t.p(s); }; twice(&mut g); g(5); }
    }
    temps {
        chain => |t| { t.p(Get(mk(t, 1)).id(t).0.1); t.p(9); }
        if_cond => |t| { if val(&mk(t, 1)) == 1 { t.p(9); } while val(&mk(t, t.n.get() as u64)) < 5 { t.p(8); } t.p(7); }
        guard => |t| { match 5 { x if val(&mk(t, 1)) == 2 => t.p(6), x if val(&mk(t, 2)) == 2 => t.p(9), _ => t.p(8) } t.p(7); }
        let_else => |t| { let Some(x) = Some(val(&mk(t, 1))).filter(|v| *v > 5) else { t.p(9); return t.out(); }; }
        while_let => |t| { let mut i = 0; while let Some(x) = Some(val(&mk(t, i))).filter(|v| *v < 2) { t.p(70 + x); i += 1; } t.p(9); }
        struct_ext => |t| { let p = (&mk(t, 1), [&mk(t, 2)], 3); t.p(9); t.p(p.0.1 + p.1[0].1); }
        block_ext => |t| { let r = { let k = D(t, 3); &mk(t, 1) }; t.p(9); t.p(r.1); }
        match_ref => |t| { let v = match &mk(t, 1) { D(_, 1) => 5, _ => 6 }; t.p(v); }
        arm_temp => |t| { let v = match 1 { 1 => val(&mk(t, 1)), _ => 0 }; t.p(9); t.p(v); }
        op_temps => |t| { let v = val(&mk(t, 1)) + val(&mk(t, 2)) * val(&mk(t, 3)); t.p(v); }
        return_temp => |t| { fn f(t: &T) -> u64 { let l = D(t, 5); return val(&mk(t, 1)); } t.p(f(t)); }
        index_temp => |t| { let a = [1u64, 2, 3]; t.p(a[val(&mk(t, 1)) as usize]); t.p(9); }
    }
    dst {
        slice_tail => |t| { let s: &Tail<[u16]> = &Tail { a: 7, b: [1, 2, 3] }; t.p(s.a as u64); t.p(s.b.len() as u64); t.p(s.b[2] as u64); t.p(std::mem::size_of_val(s) as u64); }
        dyn_tail => |t| { let s: &Tail<dyn Shape> = &Tail { a: 7, b: Sq(5) }; t.p(s.b.area()); t.p(std::mem::size_of_val(s) as u64); t.p(std::mem::align_of_val(s) as u64); let u: &Tail<dyn Pick8> = &Tail { a: 1, b: 9u8 }; t.p(u.b.pick8()); }
        upcast => |t| { let x: &dyn Sub_ = &Sq(3); t.p(x.sub()); let y: &dyn Shape = x; t.p(y.area()); t.p(y.twice()); }
        array_of_dyn => |t| { let v: [&dyn Fn(u64) -> u64; 3] = [&|x| x + 1, &fib, &|x| x * x]; for f in v { t.p(f(9)); } }
        refcell_unsize => |t| { let c: &std::cell::RefCell<[u64]> = &std::cell::RefCell::new([1, 2, 3, 4]); c.borrow_mut()[3] = 8; t.p(c.borrow().iter().sum()); t.p(c.borrow().len() as u64); }
        generic_dyn => |t| { trait V<X> { fn v(&self, x: X) -> u64; } impl V<u8> for u64 { fn v(&self, x: u8) -> u64 { *self + x as u64 } } impl V<bool> for u64 { fn v(&self, x: bool) -> u64 { *self * 2 + x as u64 } } let a: &dyn V<u8> = &5u64; let b: &dyn V<bool> = &5u64; t.p(a.v(1)); t.p(b.v(true)); }
    }
    enums {
        discriminants => |t| { t.p(Sig::A as i8 as u64); t.p(Sig::B as i8 as u64); t.p(Sig::C as u64); t.p(unsafe { std::mem::transmute::<Sig, u8>(Sig::A) } as u64); t.p(match unsafe { std::mem::transmute::<i8, Sig>(7) } { Sig::A => 1, Sig::B => 2, Sig::C => 3 }); }
        niches => |t| { for o in [None, Some(None), Some(Some(false)), Some(Some(true))] { t.p(match o { None => 1, Some(None) => 2, Some(Some(b)) => 3 + b as u64 }); } let r: [Result<&u64, u8>; 2] = [Ok(&5), Err(6)]; for x in r { t.p(match x { Ok(a) => *a, Err(b) => b as u64 }); } }
        niche_payload => |t| { for n in [Niche::X(false), Niche::X(true), Niche::Y, Niche::Z] { t.p(match &n { Niche::X(b) => *b as u64, Niche::Y => 5, Niche::Z => 6 }); t.p(match Some(n) { Some(Niche::Z) => 1, None => 2, _ => 3 }); } }
        nested_or => |t| { for p in [(1u8, Some(2u8)), (2, Some(1)), (3, None), (4, Some(9))] { t.p(match p { (1 | 2, Some(x @ (1 | 2))) => x as u64, (n, None) | (_, Some(n)) if n > 3 => 50 + n as u64, (n, _) => 90 + n as u64 }); } }
        derive_enum => |t| { #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)] enum K { A(u8, i16), B { z: i64 }, C } let v = [K::A(1, -5), K::A(1, 3), K::B { z: -1 }, K::C]; for a in v { let mut m = 0u64; for b in v { m = m * 4 + (a.cmp(&b) as i8 + 1) as u64; } t.p(m); t.p((a.clone() == a) as u64); } t.p(K::A(0, 0).partial_cmp(&K::C).is_some() as u64); }
        result_flow => |t| { fn f(x: Option<u64>) -> Option<u64> { let y = x?; if y > 3 { None } else { Some(y * 2) } } t.p(f(Some(2)).unwrap_or(9)); t.p(f(Some(5)).map_or(7, |v| v)); t.p(f(None).is_none() as u64); t.p(fails(9).map_err(|e| e as u64 + 1).and_then(|v| Ok::<u64, u64>(v)).unwrap_or_else(|e| e * 10)); }
    }
    core_lib {
        slices => |t| { let mut a = [5u64, 3, 9, 1, 7]; a.sort_unstable(); t.p(a[0] * 100 + a[4]); t.p(a.binary_search(&7).unwrap() as u64); a.reverse(); a.swap(0, 4); a.rotate_left(2); for x in a { t.p(x); } a.copy_within(1..3, 0); t.p(a[0]); for x in a.iter_mut() { *x += 1; } t.p(a.iter().copied().max().unwrap()); t.p(a[1..4].iter().sum()); t.p(a.contains(&8) as u64); }
        iters => |t| { let a = [3u64, 1, 4, 1, 5]; t.p(a.iter().zip(a.iter().skip(1)).filter(|(x, y)| x < y).count() as u64); t.p(a.windows(2).map(|w| w[0] * w[1]).sum()); t.p(a.iter().enumerate().min_by_key(|(_, x)| **x).unwrap().0 as u64); t.p(a.iter().take_while(|x| **x != 4).count() as u64); t.p(a.iter().rev().position(|x| *x == 1).unwrap() as u64); t.p((1..4u64).flat_map(|i| (0..i).map(move |j| i * j)).sum()); let mut p = a.iter().peekable(); let mut n = 0; while let Some(x) = p.next() { if p.peek().is_some_and(|y| *y > x) { n += 1; } } t.p(n); t.p(a.iter().any(|x| *x == 5) as u64); t.p((0..10u64).chain(20..22).skip_while(|x| *x < 8).fold(0, |s, x| s * 3 + x)); }
        text => |t| { t.p("héé".chars().rev().map(|c| c as u64).sum()); t.p("a,b,,c".split(',').count() as u64); t.p("  x y ".trim().len() as u64); t.p("-123".parse::<i64>().unwrap() as u64); t.p("2.5".parse::<f64>().unwrap().to_bits()); t.p('f'.to_digit(16).unwrap() as u64); t.p("z9".bytes().fold(0, |a, b| a * 256 + b as u64)); t.p("abc".cmp("abd") as i8 as u64); t.p("x".parse::<u8>().is_err() as u64); t.p("é".is_char_boundary(1) as u64); }
        numbers => |t| { t.p(7u64.pow(3)); t.p(10u32.isqrt() as u64); t.p((-7i32).div_euclid(2) as u64); t.p(200u8.checked_mul(2).is_none() as u64); t.p(u8::try_from(300i32).is_err() as u64); t.p(12345u32.reverse_bits() as u64); t.p(5i8.signum() as u64); t.p(i16::from_str_radix("-7f", 16).unwrap() as u64); t.p((3.7f32 as i8) as u64); t.p((0.1f32 + 0.2f32) as f64 as u64); t.p(1e300f64.powi(2).is_infinite() as u64); t.p((-1i128 as u128 >> 100) as u64); t.p(9u64.abs_diff(20)); t.p(1u64.leading_zeros() as u64); }
        foreign_comparisons => |t| {
            macro_rules! all { ($($x:ident)*) => { $(t.p(((3 as $x) == foreign::V(3)) as u64 + (((3 as $x) < foreign::V(4)) as u64) * 2);)* } }
            all!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64);
        }
        type_names => |t| {
            use std::any::{type_name, type_name_of_val};
            fn of<T>(_: T) -> &'static str { type_name::<T>() }
            for n in [type_name::<u8>(), type_name::<Option<String>>(), type_name::<&mut [(char, [i32; 3])]>(), type_name::<std::collections::HashMap<&str, ()>>(), type_name::<*const (f32,)>(), type_name::<crate::T>(), type_name::<Box<dyn std::fmt::Debug + Send>>(), type_name::<dyn Fn(u8) -> bool>(), type_name::<dyn Iterator<Item = u8>>(), type_name::<fn(u8, char) -> u64>(), type_name::<unsafe fn()>(), type_name_of_val("x"), of(std::mem::size_of::<u8>), of(crate::speed::arith)] { t.p(fnv(n.as_bytes())); }
        }
        // Only the bounds of the type give the types of the parameters.
        closure_in_a_field => |t| {
            struct Guard<T, D, F> where F: FnMut(&D, &mut T) { value: T, data: D, f: F }
            impl<T, D, F> Drop for Guard<T, D, F> where F: FnMut(&D, &mut T) { fn drop(&mut self) { (self.f)(&self.data, &mut self.value) } }
            let mut n = 1u32;
            { let mut g = Guard { value: &mut n, data: 1usize, f: move |&d, n| { **n = d as u32; } }; for _ in 0..3 { g.data += 1; } }
            t.p(n as u64);
        }
        positions => |t| {
            macro_rules! here { () => { (line!(), column!(), file!(), module_path!()) }; ($e:expr) => { ($e, line!()) } }
            macro_rules! name { () => {{ fn f() {} std::any::type_name_of_val(&f) }} }
            struct Foo<T>(T); impl<T> Foo<T> { fn m(&self) -> &'static str { name!() } }
            impl Tr for u8 { fn go(&self) -> &'static str { name!() } } trait Tr { fn go(&self) -> &'static str; fn all(&self) -> &'static str { name!() } }
            const AT: &str = concat!(file!(), ":", line!(), " ", module_path!());
            let nested = format!("{:?} {:?} {}", here!(), here!(
                line!()
            ), format!("{}", column!()));
            for s in [nested.as_str(), AT, name!(), (|| name!())(), Foo(1u8).m(), 1u8.go(), 1u8.all()] { t.p(fnv(s.as_bytes())); }
        }
        source_texts => |t| {
            macro_rules! show { ($($e:expr),*) => { [$(stringify!($e)),*] } }
            for s in show!(f(1, 2), (1 + 2) * 3, a.b::<u8>()[0], |x| x + 1, vec![1, 2], &mut *y, "a\"b", -1, x as u8, 'a' as u8 + b'"', call(
                one,
                two
            )) { t.p(fnv(s.as_bytes())); }
            t.p(fnv(stringify!(struct A<'a> { x: &'a str } a+b ; c , #[x] 'l: loop {} 'q' x).as_bytes()));
            let n = std::hint::black_box(1);
            let e = std::panic::catch_unwind(|| assert!(n + 1 == 3)).unwrap_err();
            t.p(fnv(e.downcast_ref::<&str>().unwrap().as_bytes()));
        }
        fn_pointers => |t| {
            fn a() {} fn b(_: u8) -> u8 { 1 } unsafe fn c(_: *const ()) {}
            let (x, y): (fn(), fn(u8) -> u8) = (a, b); let z: unsafe fn(*const ()) = c;
            t.p((x == a as fn()) as u64); t.p((z == c as unsafe fn(*const ())) as u64); t.p((format!("{y:?}") == format!("{:p}", b as *const ())) as u64);
            t.p(std::collections::HashSet::from([z, c, z]).len() as u64); t.p((z as usize == c as *const () as usize) as u64);
        }
        // Like the events of `tracing`: each one contains the address of the other.
        type_ids => |t| {
            use std::any::{Any, TypeId};
            mod a { pub struct Error(pub u64); } mod b { pub struct Error(pub u64); }
            fn id<T: 'static>(_: T) -> TypeId { TypeId::of::<T>() }
            let x: Box<dyn Any> = Box::new(a::Error(7));
            t.p(x.is::<b::Error>() as u64); t.p(x.downcast_ref::<a::Error>().map_or(0, |e| e.0)); t.p((TypeId::of::<std::io::Error>() == TypeId::of::<std::fmt::Error>()) as u64);
            t.p((TypeId::of::<Vec<a::Error>>() == TypeId::of::<Vec<b::Error>>()) as u64); t.p((TypeId::of::<Vec<a::Error>>() == TypeId::of::<Vec<a::Error>>()) as u64);
            // The name of a lifetime does not count.
            t.p((TypeId::of::<for<'x> fn(&'x u8) -> &'x u8>() == TypeId::of::<for<'y> fn(&'y u8) -> &'y u8>()) as u64);
            t.p((id("a") == id({ let s: &'static str = "b"; s })) as u64); t.p((id(|| 1) == id(|| 1)) as u64);
        }
        statics_mutual => |t| { struct Site { meta: &'static Meta, n: std::sync::atomic::AtomicU64 } struct Meta { site: &'static dyn Num, n: u64 } trait Num: Sync { fn num(&self) -> u64; } impl Num for Site { fn num(&self) -> u64 { self.n.load(std::sync::atomic::Ordering::Relaxed) } } const fn meta(site: &'static dyn Num, n: u64) -> Meta { Meta { site, n } } static SITE: Site = Site { meta: &META, n: std::sync::atomic::AtomicU64::new(3) }; static META: Meta = meta(&SITE, 4); struct Cycle(&'static Cycle, u64); static CYCLE: Cycle = Cycle(&CYCLE, 9); t.p(SITE.meta.site.num()); SITE.n.store(8, std::sync::atomic::Ordering::Relaxed); t.p(META.site.num() + SITE.meta.n); t.p(CYCLE.0.0.1); t.p(std::ptr::eq(CYCLE.0, &CYCLE) as u64); SITE.n.store(3, std::sync::atomic::Ordering::Relaxed) }
        derive_in_const_block => |t| { trait P { type I; fn make(x: u32) -> Self; fn all() -> u64; } #[derive(PartialEq, Clone, Hash, Debug)] struct F(<F as P>::I); const _: () = { #[derive(PartialEq, PartialOrd, Clone, Hash, Debug)] pub struct In(u32); impl P for F { type I = In; fn make(x: u32) -> F { F(In(x)) } fn all() -> u64 { (In(1) < In(2)) as u64 } } }; let (a, b) = (F::make(3), F::make(4)); t.p((a == b) as u64); t.p((a == a.clone()) as u64); t.p(F::all()); t.p(fnv(format!("{b:?}").as_bytes())); }
        forwarded_trait_future => |t| { enum Via {} trait Get<S, M = Via>: Sized { type No; fn get(n: u64, s: &S) -> impl Future<Output = Result<Self, Self::No>> + Send; } struct Raw(u64); impl<S: Send + Sync> Get<S> for Raw { type No = u8; async fn get(n: u64, _s: &S) -> Result<Self, u8> { if later(1, n).await > 8 { Err(9) } else { Ok(Raw(n + 1)) } } } trait Ext { fn one<E: Get<(), M> + 'static, M: 'static>(self) -> impl Future<Output = Result<E, E::No>> + Send; fn two<E: Get<S, M> + 'static, S: Send + Sync, M: 'static>(self, s: &S) -> impl Future<Output = Result<E, E::No>> + Send; } impl Ext for u64 { fn one<E: Get<(), M> + 'static, M: 'static>(self) -> impl Future<Output = Result<E, E::No>> + Send { self.two(&()) } fn two<E: Get<S, M> + 'static, S: Send + Sync, M: 'static>(self, s: &S) -> impl Future<Output = Result<E, E::No>> + Send { E::get(self, s) } } struct Form(u64); impl<S: Send + Sync> Get<S> for Form { type No = u8; async fn get(n: u64, _s: &S) -> Result<Self, u8> { let Raw(n) = n.one::<Raw, _>().await?; Ok(Form(n * 10)) } } for n in [1, 5, 9] { let mut f = pin!(Form::get(n, &'x')); let mut turns = 0; let r = loop { turns += 1; if let Some(r) = step(f.as_mut()) { break r; } }; t.p(match r { Ok(f) => f.0, Err(e) => 1000 + e as u64 }); t.p(turns); } let mut f = pin!(3u64.two::<Raw, _, _>(&1u8)); t.p(loop { if let Some(r) = step(f.as_mut()) { break r.map_or(0, |r| r.0); } }); }
        await_trait_method => |t| { trait Get<S>: Sized { type No; fn get(n: &mut u64, s: &S) -> impl Future<Output = Result<Self, Self::No>> + Send; fn twice(n: u64) -> impl Future<Output = u64> { async move { n * 2 } } } struct V(u64); impl<S: Send + Sync> Get<S> for V { type No = String; async fn get(n: &mut u64, _s: &S) -> Result<Self, Self::No> { *n += later(2, 5u64).await; if *n > 20 { Err("too_many".into()) } else { Ok(V(*n)) } } } async fn go(n: &mut u64) -> u64 { match V::get(n, &()).await { Ok(v) => v.0 + <V as Get<u8>>::twice(4).await, Err(e) => 100 + e.len() as u64 } } let mut n = 4; for _ in 0..4 { let mut f = pin!(go(&mut n)); let mut turns = 0; let r = loop { turns += 1; if let Some(r) = step(f.as_mut()) { break r; } }; t.p(r); t.p(turns); } }
        promoted_by_value => |t| { use std::borrow::Cow; struct M { version: u64, name: Cow<'static, str>, sums: Cow<'static, [u8]>, more: Option<String> } enum L { Own(Vec<M>), Lent(&'static [M]) } struct All { list: L } fn all() -> All { All { list: L::Lent(&[M { version: 41, name: Cow::Borrowed("one"), sums: Cow::Borrowed(&[1, 2, 3]), more: None }, M { version: 42, name: Cow::Borrowed("two"), sums: Cow::Borrowed(&[4]), more: None }]) } } fn none() -> &'static Option<Vec<u8>> { &None } fn deep(n: u64) -> u64 { let a = [n; 40]; if n == 0 { 0 } else { std::hint::black_box(&a)[7] + deep(n - 1) } } let (a, n) = (all(), none()); t.p(deep(20)); for m in match &a.list { L::Own(v) => &v[..], L::Lent(l) => l } { t.p(m.version); t.p(fnv(m.name.as_bytes())); t.p(fnv(&m.sums)); t.p(m.more.is_none() as u64); } t.p(n.is_none() as u64); }
        macro_texts => |t| {
            #[allow(unused)] macro_rules! body { ($a:expr, $b:tt, $c:ident, $t:ty, $l:literal, $lt:lifetime, $p:path) => {[ stringify!($a+$b), stringify!($c.x+1), stringify!(Vec<$t>::new()), stringify!(a::<u8>(b)?), stringify!(-$l), stringify!(&$lt $t), stringify!($p(x)), stringify!(f($a,$a)), stringify!({$a}), stringify!( { $c:$a }), stringify!(x.y.z), stringify!($a$c), stringify!($b.$c), stringify!($c!($a)), stringify!(a<=b&&!c), stringify!(vec![1,2]), stringify!($a;$b,) ]} }
            macro_rules! again { ($($t:tt)*) => { stringify!($($t)*) } }
            for s in body!(1 + 2, x, foo, Vec<u8>, 5, 'a, a::b) { t.p(fnv(s.as_bytes())); }
            for s in body!(f(1), (x,y), foo,u8,"s",'a,std::x::<u8>) { t.p(fnv(s.as_bytes())); }
            for s in [again!(a . b  +c), again!({x:1 }), again!({ x:1}), stringify!(a /* c */ + b
                * c), stringify!(for<'a> fn(&'a u8), a.0.1, x...y, #![a], $x)] { t.p(fnv(s.as_bytes())); }
        }
        assert_texts => |t| {
            fn msg(f: impl FnOnce()) -> u64 { let e = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_err(); fnv(e.downcast_ref::<&str>().unwrap().as_bytes()) }
            macro_rules! says { ($($e:expr),* $(,)?) => { $(t.p(msg(|| assert!($e)));)* } }
            macro_rules! pair { ($a:expr, $b:expr) => { t.p(msg(|| assert!($a==$b))); t.p(msg(|| assert!($a.eq(&$b)&&true))); t.p(msg(|| assert!($a*2 == $b))); } }
            struct S { a: usize, b: Vec<u8> } impl S { fn t<T>(&self, _: T) -> bool { self.b.is_empty() } }
            let v = std::hint::black_box(5usize); let s = S { a: 1, b: vec![] }; let l = &[1u8, 2, 3][..]; let o = Some(3); let r = &v;
            pair!(v, 6); pair!(v+1, v*2);
            t.p(msg(|| assert!(s.a==2))); t.p(msg(|| assert!(S{a:1,b:vec![1,2]}.t(1,)))); t.p(msg(|| assert!(l[..2]==l[1..=2]))); t.p(msg(|| assert!(*r==- 1i32 as usize))); t.p(msg(|| assert!((| x : usize |x==1)(v)))); t.p(msg(|| assert!((||false)())));
            t.p(msg(|| assert!(matches!( o, Some( 1 )|None )))); t.p(msg(|| assert!(o.map(|x|{x+1})==None::<i32>))); t.p(msg(|| assert!(<Vec<Vec<u8>>>::new().len()==1))); t.p(msg(|| assert!(<usize as Default>::default()==v)));
            t.p(msg(|| assert!(match v { 1=>true, 2 => { true } _=>false }))); t.p(msg(|| assert!(if let Some(x)=o { x==1 } else if v==2 {true} else {false}))); t.p(msg(|| assert!((v,).0==1))); t.p(msg(|| assert!([v;2]==[1,1,]))); t.p(msg(|| assert!(!( v == 5 )))); t.p(msg(|| assert!((1..3).contains(&v)))); t.p(msg(|| assert!({let x = 1;x==v}))); t.p(msg(|| assert!(::std::mem::size_of::<&'static u8>()==1)));
            says!(v<=1, v & 1==0, (v>9||v<3)&&true);
        }
        type_names_with_lifetimes => |t| {
            use std::any::type_name as n; use std::borrow::Cow;
            struct A<'a>(#[allow(unused)] &'a u8); struct B<'a, 'b, T>(#[allow(unused)] &'a T, #[allow(unused)] &'b T); struct D<T>(#[allow(unused)] T); struct E<'a, const N: usize>(#[allow(unused)] &'a [u8; N]);
            #[allow(unused)] trait Tr<'a> { fn m(&self) {} } #[allow(unused)] trait G<'a, T> { type O; } #[allow(unused)] trait H<T> { fn h(&self) {} }
            #[allow(unused)] impl<'a> A<'a> { fn f() -> &'static str { fn i() {} of(i) } fn g<'b, T>(_: &'b T) {} }
            impl<'a> Tr<'a> for A<'a> {} struct S; impl<'a> Tr<'a> for S {} impl H<u8> for S {} impl H<u16> for S { fn h(&self) {} }
            fn of<T>(_: T) -> &'static str { std::any::type_name::<T>() }
            #[allow(unused)] fn late<'a>(_: &'a u8) {} #[allow(unused)] fn early<'a: 'a, T>(_: &'a T) {}
            for s in [n::<A<'static>>(), n::<B<u8>>(), n::<D<A>>(), n::<E<3>>(), n::<&'static u8>(), n::<Cow<'static, str>>(), n::<dyn Tr<'static>>(), n::<dyn G<'static, u8, O = u16>>(), n::<dyn for<'x> Tr<'x>>(), n::<fn(&u8) -> A<'_>>(), n::<for<'a> fn(A<'a>, &'a u8)>(), n::<std::slice::Iter<'static, u8>>(), n::<dyn Fn(&u8) -> A<'_>>(), n::<(A, [A; 2])>(), A::f(), of(A::g::<u8>), of(<A as Tr>::m), of(<S as Tr>::m), of(<S as H<u8>>::h), of(<S as H<u16>>::h), of(late), of(early::<u8>), n::<Box<dyn Iterator<Item = A<'static>>>>()] { t.p(fnv(s.as_bytes())); }
        }
        packed_operands => |t| { #[repr(C, packed)] #[derive(Clone, Copy)] struct P { b: u8, start: *const u32, end: *const u32, x: f64, y: f64, z: f32, n: i32, s: u32, m: usize } #[inline(never)] fn all(p: &P, o: &mut [f64; 3]) -> u64 { let len = unsafe { p.end.offset_from(p.start) } as u64; let mid = unsafe { p.start.add(p.m) }; o[0] = p.x.powi(p.n); o[1] = p.x.mul_add(p.y, p.x) + p.y.sqrt(); o[2] = (p.z.powi(p.n) + p.z.max(p.y as f32)) as f64; len * 1000 + unsafe { *mid } as u64 + p.m.rotate_left(p.s) as u64 + p.b as u64 } let v = [10u32, 20, 30, 40, 50]; let r = v.as_ptr_range(); let p = P { b: 1, start: r.start, end: r.end, x: 1.5, y: 4.0, z: 0.5, n: 3, s: 5, m: 2 }; let ps = [p, P { m: 4, ..p }]; for _ in 0..200 { for p in &ps { let mut o = [0.0; 3]; let n = all(p, &mut o); std::hint::black_box((n, o)); } } for p in &ps { let mut o = [0.0; 3]; t.p(all(p, &mut o)); for x in o { t.p(x.to_bits()); } } }
        promoted_constants => |t| { enum E { Text(&'static str), Own(Box<str>), Tag(G), Unit } enum G { In, Out(Option<String>) } impl E { const O: E = E::Text("own"); fn n(&self) -> u64 { match self { E::Text(s) => fnv(s.as_bytes()), E::Own(s) => s.len() as u64, E::Tag(G::In) => 1, E::Tag(G::Out(o)) => 2 + o.is_some() as u64, E::Unit => 4 } } } const TOP: E = E::Tag(G::Out(None)); struct Q<'a> { all: Vec<&'a [E]> } impl<'a> Q<'a> { fn add(&mut self, s: &'a [E]) { self.all.push(s) } } #[inline(never)] fn fill(q: &mut Q<'_>) { const OPEN: E = E::Text("("); const IN: E = E::Tag(G::In); const SAME: E = OPEN; const PAIR: (E, u64) = (E::Unit, 9); q.add(&[OPEN, IN, SAME]); q.add(&[TOP, E::O]); q.add(std::slice::from_ref(&PAIR.0)); } fn deep(n: u64) -> u64 { let a = [n; 40]; if n == 0 { 0 } else { std::hint::black_box(&a)[7] + deep(n - 1) } } let own = [E::Own("abc".into())]; let mut q = Q { all: vec![&own] }; fill(&mut q); t.p(deep(20)); for s in &q.all { for e in *s { t.p(e.n()); } } }
        statics_temporaries => |t| { struct N<const L: usize>([u8; L]); impl<const L: usize> N<L> { const fn new(s: &str) -> Self { let (s, mut o, mut i) = (s.as_bytes(), [0; L], 0); while i < L { o[i] = s[i]; i += 1; } N(o) } const fn text(&self) -> &str { match std::str::from_utf8(&self.0) { Ok(s) => s, Err(_) => panic!() } } } struct Set { names: &'static [&'static str], n: u64 } const fn set(names: &'static [&'static str], n: u64) -> Set { Set { names, n } } static S: Set = set(&[{ const A: N<4> = N::new("abcd"); A.text() }, { const B: N<2> = N::new("ef"); B.text() }], 3); const C: Set = set(&[{ const A: N<3> = N::new("xyz"); A.text() }], 4); fn deep(n: u64) -> u64 { let a = [n; 40]; if n == 0 { 0 } else { std::hint::black_box(&a)[7] + deep(n - 1) } } let (s, c) = (&S, C); t.p(deep(20)); for x in s.names.iter().chain(c.names) { t.p(fnv(x.as_bytes())); } t.p(s.n + c.n); }
        statics => |t| { static A: [u64; 3] = [1, 2, 3]; static B: &[u64] = &A; static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(5); const F: fn(u64) -> u64 = fib; const L: usize = B2.len(); const B2: &str = "abcd"; t.p(B[2]); t.p((B.as_ptr() == A.as_ptr()) as u64); let o = N.swap(5, std::sync::atomic::Ordering::SeqCst); t.p(o); t.p(F(10)); t.p([0u8; L].len() as u64); }
        operators => |t| { #[derive(Clone, Copy)] struct V(i64); impl std::ops::Neg for V { type Output = V; fn neg(self) -> V { V(-self.0) } } impl std::ops::Not for V { type Output = u64; fn not(self) -> u64 { 77 } } impl std::ops::IndexMut<usize> for M { fn index_mut(&mut self, i: usize) -> &mut u64 { &mut self.0 } } t.p((-V(3)).0 as u64); t.p(!V(1)); let mut m = M(1); m[4] += 6; m[1] *= 2; t.p(m.0); let r = &3u64; t.p(r + 4); t.p(*r * *r); }
        assoc_consts => |t| { trait Z { const N: usize; const M: usize = Self::N * 2; fn arr() -> [u8; 4] { [Self::M as u8; 4] } } impl Z for u8 { const N: usize = 3; } impl Z for u16 { const N: usize = 4; const M: usize = 1; } fn s<X: Z>() -> u64 { X::arr().iter().map(|x| *x as u64).sum() } t.p(s::<u8>()); t.p(s::<u16>()); t.p(<u8 as Z>::M as u64); }
    }
    // Minimal probes: a single construct per case, without `for` when it is not the subject.
    system {
        signals => |t| {
            use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
            static SEEN: AtomicU64 = AtomicU64::new(0);
            unsafe extern "C" { fn signal(s: i32, h: usize) -> usize; fn raise(s: i32) -> i32; }
            extern "C" fn on(s: i32) { SEEN.fetch_add(s as u64, SeqCst); }
            let wait = |n: u64| { let from = std::time::Instant::now(); while SEEN.load(SeqCst) != n && from.elapsed().as_secs() < 5 { std::thread::yield_now(); } SEEN.load(SeqCst) };
            SEEN.store(0, SeqCst);
            unsafe {
                t.p(signal(10, on as *const () as usize) as u64); t.p(raise(10) as u64); t.p(wait(10)); t.p(raise(10) as u64); t.p(wait(20));
                t.p((signal(10, 1) == on as *const () as usize) as u64); t.p(raise(10) as u64); t.p(signal(10, 0) as u64); t.p(SEEN.load(SeqCst));
            }
        }
        command => |t| {
            use std::{io::{Read, Write}, process::{Command, Stdio}};
            t.p(Command::new("sh").args(["-c", "exit 3"]).status().unwrap().code().unwrap() as u64);
            let o = Command::new("sh").args(["-c", "echo $A; pwd; echo err >&2"]).env("A", "greeting").current_dir("/usr").output().unwrap();
            t.p(o.status.success() as u64); t.p(fnv(&o.stdout)); t.p(fnv(&o.stderr));
            let mut c = Command::new("tr").args(["a-z", "A-Z"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            c.stdin.take().unwrap().write_all(b"abc").unwrap();
            let mut s = String::new(); c.stdout.take().unwrap().read_to_string(&mut s).unwrap();
            t.p(fnv(s.as_bytes())); t.p(c.wait().unwrap().success() as u64);
            t.p((Command::new("/does/not/exist").spawn().unwrap_err().kind() == std::io::ErrorKind::NotFound) as u64);
        }
        split_paths => |t| { for p in std::env::split_paths("/a:/b/c::d") { t.p(fnv(p.as_os_str().as_encoded_bytes())); } }
        backtrace => |t| { let b = std::backtrace::Backtrace::disabled(); t.p((b.status() == std::backtrace::BacktraceStatus::Disabled) as u64); let _ = std::backtrace::Backtrace::force_capture(); t.p(1); }
    }
    probes {
        for_array_2 => |t| { for x in [11u64, 12] { t.p(x); } }
        for_array_4 => |t| { for x in [11u64, 12, 13, 14] { t.p(x); } }
        for_slice_4 => |t| { for x in &[11u64, 12, 13, 14] { t.p(*x); } }
        for_vec => |t| { let mut v = Vec::new(); v.push(11u64); v.push(12); v.push(13); for x in v { t.p(x); } }
        for_range => |t| { for x in 11..15u64 { t.p(x); } }
        trace_only => |t| { t.p(11); t.p(12); t.p(13); t.p(14); }
        match_only => |t| { const K: u64 = 4; fn f(x: u64) -> u64 { match x { 1 | 2 => 1, K => 2, 5..10 => 3, _ => 4 } } t.p(f(1)); t.p(f(4)); t.p(f(8)); t.p(f(100)); }
        enum_only => |t| { fn f(e: E) -> u64 { match e { E::A => 0, E::B(n @ 1..=9) => n as u64, E::B(_) => 77, E::C { y, .. } => y + 10 } } t.p(f(E::A)); t.p(f(E::B(4))); t.p(f(E::C { x: 1, y: 2 })); t.p(f(E::B(50))); }
        slice_pat_only => |t| { fn f(s: &[u64]) -> u64 { match s { [] => 0, [x] => *x, [a, .., b] if a + b > 3 => 40 + b, [a, rest @ ..] => 60 + rest.len() as u64 } } t.p(f(&[])); t.p(f(&[1])); t.p(f(&[1, 2])); t.p(f(&[1, 2, 3, 4])); }
        dyn_only => |t| { t.p(stat(&Sq(3))); t.p(stat(&Re(2, 3))); t.p(dynamic(&Sq(3))); t.p(dynamic(&Re(2, 3))); }
        option_drop => |t| { let o = Some(D(t, 1)); t.p(9); }
        tuple_drop => |t| { let o = (D(t, 1), D(t, 2)); t.p(9); }
        index_assign_op => |t| { let mut m = M(3); m += 4; t.p(m.0); t.p(m[0]); t.p(*m); }
        compound_order => |t| { let mut k = 0u64; let mut a = [0u64, 0, 0]; a[{ k += 1; k as usize }] += { k += 1; k }; t.p(a[0]); t.p(a[1]); t.p(a[2]); }
        wildcard_let => |t| { let _ = mk(t, 1); t.p(9); }
        and_temp => |t| { let b = val(&mk(t, 1)) == 1 && t.n.get() == 2; t.p(b as u64); }
        binding_guard => |t| { match Some(D(t, 1)) { Some(d) => t.p(9), None => {} } t.p(8); }
    }
    intrinsics {
        copy_fixed => |t| {
            fn go<const N: usize, T: Copy + Into<u64>>(t: &T2, a: &mut [T], from: usize, to: usize) { unsafe { let p = a.as_mut_ptr(); std::ptr::copy(p.add(from), p.add(to), N); } t.0.p(a.iter().fold(0u64, |h, x| h.wrapping_mul(31).wrapping_add((*x).into()))); }
            struct T2<'a>(&'a H);
            for k in 0..3u8 {
                let h = H(Cell::new(0)); let out = t; let t = T2(&h);
                let mut b: [u8; 90] = std::array::from_fn(|i| i as u8 + k);
                go::<0, _>(&t, &mut b, 0, 5); go::<1, _>(&t, &mut b, 0, 5); go::<3, _>(&t, &mut b, 1, 2); go::<7, _>(&t, &mut b, 9, 6); go::<13, _>(&t, &mut b, 20, 22); go::<64, _>(&t, &mut b, 3, 10); go::<65, _>(&t, &mut b, 12, 2);
                let mut w: [u32; 24] = std::array::from_fn(|i| i as u32 * 77 + k as u32);
                go::<1, _>(&t, &mut w, 3, 4); go::<5, _>(&t, &mut w, 3, 4); go::<16, _>(&t, &mut w, 7, 1); go::<17, _>(&t, &mut w, 0, 6);
                out.p(h.0.get());
            }
        }
        copy_counted => |t| {
            fn go(a: &mut [[u8; 3]], n: usize) { unsafe { let p = a.as_mut_ptr(); std::ptr::copy(p, p.add(2), n); } }
            for n in [0usize, 1, 2, 5, 17, 30] { let h = H(Cell::new(0)); let out = t; let t = &h; let mut a: [[u8; 3]; 32] = std::array::from_fn(|i| [i as u8, 100 + i as u8, 200 + i as u8]); go(&mut a, n); for x in &a[..4] { t.p(x[0] as u64 * 1000 + x[2] as u64); } t.p(a[31][1] as u64); out.p(h.0.get()); }
            let (a, mut b) = ([(); 4], [(); 4]);
            for n in 0..4 { unsafe { std::ptr::copy_nonoverlapping(a.as_ptr(), b.as_mut_ptr(), n); } t.p(b.len() as u64); }
        }
        select => |t| {
            use std::hint::select_unpredictable as sel;
            fn two<T: Copy>(b: bool, x: T, y: T) -> (T, T) { (sel(b, x, y), sel(!b, x, y)) }
            for i in 0..6u64 {
                let h = H(Cell::new(0)); let out = t; let t = &h;
                let b = i % 3 == 1;
                let r = two(b, i as u8, 200); t.p(r.0 as u64); t.p(r.1 as u64);
                let r = two(b, i as u16 * 300, 7); t.p(r.0 as u64); t.p(r.1 as u64);
                let r = two(b, i as f32, -1.5); t.p(r.0.to_bits() as u64); t.p(r.1.to_bits() as u64);
                let r = two(b, (i as u128) << 70 | 5, u128::MAX - i as u128); t.p((r.0 >> 64) as u64); t.p(r.0 as u64); t.p((r.1 >> 64) as u64); t.p(r.1 as u64);
                let r = two(b, "abc", "defgh"); t.p(r.0.len() as u64); t.p(r.1.as_bytes()[0] as u64);
                let r = two(b, [i, 2, 3], [4, 5, i]); t.p(r.0[0] * 100 + r.0[2]); t.p(r.1[0] * 100 + r.1[2]);
                let r = two(b, [i as u8, 2, 3], [4, 5, 6]); t.p(r.0[2] as u64); t.p(r.1[0] as u64);
                two(b, (), ());
                let (mut x, mut y) = (i, 50); if i > 2 { (x, y) = (sel(b, x, y), sel(b, y, x)); } t.p(x); t.p(y); out.p(h.0.get());
            }
        }
        select_drop => |t| { for i in 0..3 { let d = std::hint::select_unpredictable(i == 1, D(t, 1), D(t, 2)); t.p(d.1 + 10); } }
        wide_parts => |t| {
            fn cut(s: &[u16], a: usize, b: usize) -> &[u16] { &s[a..b] }
            fn swap(mut s: &str) -> &str { for _ in 0..2 { s = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(s.as_ptr().add(1), s.len() - 1)) }; } s }
            let v: Vec<u16> = (0..40).collect();
            for i in 0..5 { let c = cut(&v, i, 40 - i * 3); t.p(c.len() as u64); t.p(c[c.len() - 1] as u64); t.p(swap("greeting").len() as u64); t.p(swap("été").len() as u64); }
            let mut m = [1u8, 2, 3, 4, 5];
            for _ in 0..3 { let (a, b) = m.split_at_mut(2); a[0] += b.len() as u8; b[2] += a.len() as u8; }
            for x in m { t.p(x as u64); }
        }
        fill => |t| {
            fn arr<const N: usize, T: Copy>(x: T, at: usize) -> [T; N] { let mut a = [x; N]; let y = a[N - 1]; a[at] = y; a }
            fn sum<T: Copy + Into<u64>>(a: &[T]) -> u64 { a.iter().fold(7, |h, x| h.wrapping_mul(33).wrapping_add((*x).into())) }
            for k in 0..3u8 {
                let h = H(Cell::new(0)); let out = t; let t = &h;
                t.p(sum(&arr::<17, u8>(250 + k, 3))); t.p(sum(&arr::<20, u8>(k, 0))); t.p(sum(&arr::<23, bool>(k == 1, 5))); t.p(sum(&arr::<64, u8>(128 + k, 9))); t.p(sum(&arr::<65, u8>(255, 9))); t.p(sum(&arr::<1000, u8>(k, 999)));
                t.p(sum(&arr::<40, u16>(0x101 * k as u16, 1))); t.p(sum(&arr::<40, u16>(300, 1))); t.p(sum(&arr::<33, u64>(0, 1))); t.p(sum(&[0u32; 100])); t.p(sum(&[u32::MAX; 19])); t.p(sum(&[1u32; 19]));
                let mut s = (1u64, [k; 29], 2u64); s.1[28] = 9; let p = Box::new((s, [s.1[0]; 50])); t.p(p.0.0 + p.0.2 + sum(&p.0.1) % 1000 + sum(&p.1) % 1000); out.p(h.0.get());
            }
        }
        constructor_visibility => |t| { t.p(super::outer::inner::direct(3)); t.p(super::outer::inner::mapped(4)); }
        names_from_globs => |t| { t.p(super::names::seen()); t.p(super::names::by_name()); }
        impl_in_a_block => |t| { t.p(super::block_impls::found()); }
        opaque_of_a_supertrait => |t| {
            use super::opaque::*;
            t.p(Bag { v: vec![4, 5, 6], s: "ab" }.total());
        }
        macro_with_a_last_semicolon => |t| {
            macro_rules! fail { ($e:expr) => { return Err($e); } }
            #[allow(semicolon_in_expressions_from_macros)]
            fn f(n: u64) -> Result<u64, u64> { match n { 0 | 1 => Ok(n), _ => fail!(n * 2) } }
            t.p(f(1).unwrap()); t.p(f(4).unwrap_err());
        }
        slices_of_options => |t| {
            t.p(Some(5u16).as_slice()[0] as u64);
            t.p(None::<Box<u8>>.as_slice().len() as u64);
            t.p(*Some(Box::new(4u64)).as_mut_slice()[0]);
        }
        length_from_type_ids => |t| {
            use std::any::TypeId;
            const A: &[TypeId] = &[TypeId::of::<u8>(), TypeId::of::<D<'static>>()];
            const N: usize = A.len() + 1;
            const ALL: [TypeId; N] = [TypeId::of::<()>(); N];
            t.p(ALL.len() as u64); t.p((ALL[0] == A[0]) as u64);
        }
        included_files => |t| {
            static B: &[u8] = include_bytes!("data.bin");
            const N: usize = include_bytes!("data.bin").len();
            macro_rules! text { ($p:expr) => { include_str!($p) }; }
            t.p(N as u64); for b in B { t.p(*b as u64); }
            for x in [text!("data.txt"), concat!("a", include_str!("data.txt")), include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/../src/data.txt"))] { t.p(x.len() as u64); t.p(x.chars().map(|c| c as u64).sum()); }
        }
        sse2 => |t| { use std::arch::x86_64::*; fn add(h: &mut u64, v: u64) { *h = (*h ^ v).wrapping_mul(0x100000001b3).rotate_left(17); } let mut h = 1u64; unsafe {
            let (a, b, n) = (_mm_setr_epi16(-3, 700, 32767, -32768, 5, -1, 256, 9000), _mm_setr_epi16(12, -700, 32767, 2, -5, -1, 300, 11), _mm_cvtsi32_si128(3));
            for v in [_mm_packs_epi32(a, b), _mm_packs_epi16(a, b), _mm_packus_epi16(a, b), _mm_avg_epu8(a, b), _mm_avg_epu16(a, b), _mm_madd_epi16(a, b), _mm_mulhi_epi16(a, b), _mm_mulhi_epu16(a, b), _mm_sll_epi16(a, n), _mm_sll_epi32(a, n), _mm_sll_epi64(a, n), _mm_srl_epi16(a, n), _mm_srl_epi32(a, n), _mm_srl_epi64(a, n), _mm_sra_epi16(a, n), _mm_sra_epi32(a, n)] { let r: [u64; 2] = std::mem::transmute(v); add(&mut h, r[0]); add(&mut h, r[1]); t.p(h); }
            let (x, y, p, q) = (_mm_setr_ps(1.5, -2.5, f32::NAN, 4e9), _mm_setr_ps(1.25, 7.0, 3.0, -0.0), _mm_setr_pd(2.5, -1e300), _mm_setr_pd(-2.5, f64::NAN));
            for v in [_mm_castps_si128(_mm_min_ps(x, y)), _mm_castps_si128(_mm_max_ps(x, y)), _mm_castps_si128(_mm_min_ss(x, y)), _mm_castps_si128(_mm_max_ss(x, y)), _mm_castpd_si128(_mm_min_pd(p, q)), _mm_castpd_si128(_mm_max_pd(p, q)), _mm_castpd_si128(_mm_min_sd(p, q)), _mm_castpd_si128(_mm_max_sd(p, q)), _mm_cvtps_epi32(x), _mm_cvttps_epi32(x), _mm_cvtpd_epi32(p), _mm_cvttpd_epi32(p)] { let r: [u64; 2] = std::mem::transmute(v); add(&mut h, r[0]); add(&mut h, r[1]); } t.p(h);
            for v in [_mm_cvtss_si32(x) as i64, _mm_cvttss_si32(x) as i64, _mm_cvtss_si64(x), _mm_cvttss_si64(x), _mm_cvtsd_si32(p) as i64, _mm_cvttsd_si32(p) as i64, _mm_cvtsd_si64(q), _mm_cvttsd_si64(q)] { add(&mut h, v as u64); } t.p(h);
            _mm_sfence(); _mm_lfence(); _mm_mfence(); _mm_pause();
        } }
        vectors => |t| { use std::arch::x86_64::*;
            fn mix(h: &H, v: __m128i) { let r: [u64; 2] = unsafe { std::mem::transmute(v) }; h.p(r[0]); h.p(r[1]); }
            let ints = [[0u64, u64::MAX], [0x8000_7fff_0001_ff80, 0x7f80_00ff_8000_0000], [0x0102_0304_0506_0708, 0x8070_6050_4030_2010], [0xffff_0000_8000_7fff, 0x0000_0001_ffff_fffe], [0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000]];
            let all: Vec<__m128i> = ints.iter().map(|x| unsafe { _mm_loadu_si128(x.as_ptr().cast()) }).collect();
            unsafe {
                // Lane by lane: each family of instructions has its digest.
                let run = |f: &dyn Fn(&H, __m128i, __m128i)| { let h = H(Cell::new(1)); for a in &all { for b in &all { f(&h, *a, *b); } } t.p(h.0.get()); };
                run(&|h, a, b| for v in [_mm_and_si128(a, b), _mm_or_si128(a, b), _mm_xor_si128(a, b), _mm_andnot_si128(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_add_epi8(a, b), _mm_add_epi16(a, b), _mm_add_epi32(a, b), _mm_add_epi64(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_sub_epi8(a, b), _mm_sub_epi16(a, b), _mm_sub_epi32(a, b), _mm_sub_epi64(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_adds_epi8(a, b), _mm_adds_epi16(a, b), _mm_adds_epu8(a, b), _mm_adds_epu16(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_subs_epi8(a, b), _mm_subs_epi16(a, b), _mm_subs_epu8(a, b), _mm_subs_epu16(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_cmpeq_epi8(a, b), _mm_cmpeq_epi16(a, b), _mm_cmpeq_epi32(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_cmpgt_epi8(a, b), _mm_cmpgt_epi16(a, b), _mm_cmpgt_epi32(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_cmplt_epi8(a, b), _mm_cmplt_epi16(a, b), _mm_cmplt_epi32(a, b)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_max_epu8(a, b), _mm_min_epu8(a, b), _mm_max_epi16(a, b), _mm_min_epi16(a, b), _mm_mullo_epi16(a, b), _mm_mul_epu32(a, b)] { mix(h, v) });
                run(&|h, a, _| for v in [_mm_movemask_epi8(a), _mm_movemask_ps(_mm_castsi128_ps(a)), _mm_movemask_pd(_mm_castsi128_pd(a)), _mm_movemask_epi8(_mm_cmpeq_epi8(a, _mm_setzero_si128()))] { h.p(v as u64) });
                run(&|h, a, _| for v in [_mm_slli_epi16::<3>(a), _mm_slli_epi32::<9>(a), _mm_slli_epi64::<33>(a), _mm_srli_epi16::<5>(a), _mm_srli_epi32::<31>(a), _mm_srli_epi64::<1>(a), _mm_srai_epi16::<15>(a), _mm_srai_epi32::<7>(a), _mm_srai_epi16::<20>(a), _mm_slli_epi32::<40>(a)] { mix(h, v) });
                run(&|h, a, b| for v in [_mm_unpacklo_epi8(a, b), _mm_unpackhi_epi8(a, b), _mm_unpacklo_epi16(a, b), _mm_unpackhi_epi32(a, b), _mm_unpacklo_epi64(a, b), _mm_shuffle_epi32::<0b01_11_00_10>(a), _mm_shufflehi_epi16::<0b00_01_10_11>(a), _mm_srli_si128::<5>(a), _mm_slli_si128::<11>(a)] { mix(h, v) });
                run(&|h, a, _| { for v in [_mm_extract_epi16::<0>(a), _mm_extract_epi16::<7>(a), _mm_cvtsi128_si32(a)] { h.p(v as u64) } h.p(_mm_cvtsi128_si64(a) as u64); mix(h, _mm_insert_epi16::<3>(a, 0x1234)); mix(h, _mm_insert_epi16::<6>(a, -2)); });
                run(&|h, a, _| { let x = a; mix(h, _mm_set1_epi8(_mm_cvtsi128_si32(x) as i8)); mix(h, _mm_set1_epi16(_mm_extract_epi16::<2>(x) as i16)); mix(h, _mm_set1_epi32(_mm_cvtsi128_si32(x))); mix(h, _mm_set1_epi64x(_mm_cvtsi128_si64(x))); });
                let (p, q) = (_mm_setr_ps(1.5, -2.5, 3.0, -0.0), _mm_setr_ps(1.5, 7.25, -3.0, 0.0));
                let (r, s) = (_mm_setr_pd(2.5, -1e300), _mm_setr_pd(f64::INFINITY, -1e300));
                let h = H(Cell::new(1));
                for v in [_mm_add_ps(p, q), _mm_sub_ps(p, q), _mm_mul_ps(p, q), _mm_div_ps(q, _mm_set1_ps(3.0)), _mm_xor_ps(p, q), _mm_and_ps(p, q), _mm_shuffle_ps::<0b00_11_01_10>(p, q), _mm_sqrt_ps(_mm_set1_ps(2.0))] { mix(&h, _mm_castps_si128(v)) }
                for v in [_mm_add_pd(r, s), _mm_sub_pd(r, _mm_set1_pd(0.5)), _mm_mul_pd(r, r), _mm_div_pd(r, r), _mm_unpackhi_pd(r, s)] { mix(&h, _mm_castpd_si128(v)) }
                t.p(h.0.get());
                // Vectors that live across calls, blocks and halves written on their own.
                let (mut acc, h) = (_mm_setzero_si128(), H(Cell::new(1)));
                for i in 0..200u64 { let v = all[i as usize % 5]; acc = _mm_add_epi8(acc, _mm_xor_si128(v, _mm_set1_epi8(i as i8))); if i % 7 == 0 { mix(&h, acc); acc = _mm_max_epu8(acc, v); } }
                let mut w: [u64; 2] = std::mem::transmute(acc); w[1] ^= 5; let mut v: __m128i = std::mem::transmute(w); v = _mm_add_epi64(v, acc); mix(&h, v); w = std::mem::transmute(v); w[0] = 9; h.p(w[0] ^ w[1]); t.p(h.0.get());
            }
        }
        array_loops => |t| {
            use std::hint::black_box as bb;
            fn product<const N: usize>(a: &[[f64; N]; N], n: usize) -> [[f64; N]; N] { let mut r = [[0f64; N]; N]; for i in 0..n { for j in 0..n { let mut k = 0; while k < n { r[i][j] += a[i][k] * a[k][j]; k += 1; } } } r }
            let mut a = [[0f64; 6]; 6]; for i in 0..36 { a[i / 6][i % 6] = 1.0 / (i as f64 + 0.5) - 0.3; }
            for n in [0, 1, 5, 6] { for l in product(&a, bb(n)) { for x in l { t.p(x.to_bits()); } } }
            // What was written before the panic remains, in the array and in the registers.
            for (i, end) in [(0, 9), (3, 12), (7, 3), (9, 5), (2, 8)] { let (mut r, mut turns, mut s) = ([[1u32; 4]; 8], 0u64, 1.5f32);
                let bad = caught(|| { let i = bb(i); let mut k = 0; while k < bb(end) { r[i][k % 4] = r[i][k % 4] * 3 + r[k][1]; s = s * 0.75 + r[i][2] as f32; turns += 1; k += 1; } });
                t.p(bad as u64); t.p(turns); t.p(s.to_bits() as u64); for l in r { for x in l { t.p(x as u64); } } }
            // The sum is also seen through a reference.
            let mut v = [[0u64; 4]; 3]; for i in 0..3 { let mut k = 0; while k < 40 { v[i][1] += k; let w = bb(&v); if k % 16 == 5 { t.p(w[i][1]); } v[(i + 1) % 3][k as usize & 3] ^= k; k += 1; } } for l in v { for x in l { t.p(x); } }
            // Infinities, zeros and conversions between the two kinds of registers.
            let mut x = bb(1.0f64); let mut n = 0u64; while x.is_finite() { x *= -1e30; n = n * 3 + x.to_bits() % 7; } t.p(n); t.p(x.to_bits()); let mut z = bb(-0.0f32); for i in 0..5 { z = -z * i as f32; t.p(z.to_bits() as u64); } t.p((bb(3e9f64) as i32) as u64); t.p((bb(-1.0f32) as u8) as u64);
        }
        call_shapes => |t| {
            // Recursive, hence never copied into their callers. The arguments go through registers or not, whole or in pieces.
            #[derive(Clone, Copy, Debug, PartialEq)] struct Three(u8, u8, u8);
            #[derive(Clone, Copy)] struct Big([u64; 5], u8);
            fn small(n: u8, a: i16, b: bool, c: char) -> i8 { if n == 0 { (a as i8) ^ b as i8 ^ c as u32 as i8 } else { small(n - 1, a.wrapping_mul(-3), !b, char::from_u32(c as u32 + 1).unwrap()).wrapping_add(n as i8) } }
            fn slices<'a>(n: usize, a: &'a [u32], b: &'a str) -> &'a str { if n == 0 { &b[a.len().min(b.len())..] } else if a[0] % 3 == 0 { slices(n - 1, &a[1..], b) } else { slices(n - 1, a, &b[1..]) } }
            fn floats(n: u32, x: f32, y: f64, z: f32) -> f32 { if n == 0 { x - y as f32 } else { z + floats(n - 1, x * 1.25, y / 3.0, z - x) } }
            fn structs(n: u64, s: Three, b: Big) -> (Three, u128) { if n == 0 { (s, b.0[4] as u128 * b.1 as u128) } else { let (r, x) = structs(n - 1, Three(s.1, s.2, s.0 ^ n as u8), Big([b.0[4], b.0[0] ^ n, b.0[1], b.0[2], b.0[3]], b.1 + 1)); (Three(r.2, r.0, r.1), x << 1 | n as u128 & 1) } }
            fn wide(n: u32, x: u128, y: i128) -> Option<i128> { if n == 0 { y.checked_sub(x as i128) } else { wide(n - 1, x.rotate_left(7) ^ n as u128, y ^ x as i128).map(|r| r ^ n as i128) } }
            fn through(n: u32, f: &dyn Fn(u32) -> u32, g: fn(u32, u32, u32, u32) -> u32) -> u32 { if n == 0 { f(1) } else { g(n, f(n), through(n - 1, &|x| f(x) ^ n, g), 7) } }
            fn four(a: u32, b: u32, c: u32, d: u32) -> u32 { if a == 0 { b.wrapping_mul(c) ^ d } else { four(a / 2, c, d, b.wrapping_add(a)) } }
            for n in [0, 1, 5, 40] { t.p(small(n, 300 + n as i16, n % 3 == 0, 'é') as u64); t.p(floats(n as u32, 0.7, 1e3, -0.3).to_bits() as u64); t.p(through(n as u32, &|x| x * 5 + 1, four) as u64);
                let (s, x) = structs(n as u64, Three(1, 2, 3), Big([9, 8, 7, 6, 5], n)); t.p(u32::from_le_bytes([s.0, s.1, s.2, 0]) as u64); t.p(x as u64); t.p((x >> 64) as u64); let w = wide(n as u32, 3 << 100, -5 << 90); t.p(w.map_or(77, |w| (w >> 64) as u64 ^ w as u64)); }
            let v: Vec<u32> = (0..12).collect(); for n in [0, 3, 9, 11] { let s = slices(n, &v, "abcdefghijklmnopqrstuvwxyz"); t.p(s.len() as u64 * 1000 + s.bytes().next().unwrap_or(0) as u64); }
            // Panics at all depths, with values to drop on the way, then the same calls again.
            fn deep<'a>(t: &'a T, n: u64, stop: u64, s: &[u64]) -> D<'a> { let d = D(t, n); if n == stop { return D(t, s[n as usize]); } let r = deep(t, n + 1, stop, &s[..s.len() - 1]); if r.1 % 2 == 0 { D(t, d.1 + r.1) } else { D(t, 100 + d.1) } }
            let s: Vec<u64> = (0..20).map(|i| i * 3).collect(); for stop in [0, 4, 9, 10, 15] { t.p(caught(|| { let r = deep(t, 0, stop, &s); t.p(r.1); }) as u64); }
        }
        iterator_shapes => |t| {
            // Hot loops over slices, whose `Option<&T>` are tested at each turn.
            let v: Vec<u64> = (0..3000u64).map(|i| i * i % 1009).collect(); let none: &[u64] = &[];
            for s in [&v[..], &v[..1], &v[7..2900], none] {
                let mut e = 0; for (i, x) in s.iter().enumerate() { e = e * 3 % 100_003 + (i as u64 ^ x); } t.p(e);
                t.p(s.iter().zip(s.iter().skip(1)).filter(|(a, b)| a < b).count() as u64); t.p(s.iter().max().copied().unwrap_or(7)); t.p(s.iter().position(|x| *x == 1008).map_or(9999, |i| i as u64));
                t.p(s.windows(3).filter(|w| w[0] + w[2] > w[1]).count() as u64); t.p(s.chunks(7).map(|c| c.iter().sum::<u64>() ^ c.len() as u64).fold(0, |a, x| a * 5 % 1_000_003 + x));
                let w: Vec<u64> = s.iter().copied().filter(|x| x % 3 == 0).collect(); t.p(w.len() as u64); t.p(w.iter().rev().step_by(3).sum());
                let mut m = s.to_vec(); for x in m.iter_mut().rev() { *x += 3; } t.p(m.iter().chain(s).sum()); t.p(s.iter().take_while(|x| **x < 1000).skip(2).count() as u64);
            }
            // Options with other niches, and the same question asked several times.
            use std::{cmp::Ordering, num::NonZeroU8}; fn twice(x: Option<&u64>, o: Option<Ordering>, n: Option<NonZeroU8>) -> u64 { let a = match x { Some(v) => *v, None => 1 }; let b = if x.is_some() { 10 } else { 20 }; let c = match (o, x) { (Some(Ordering::Less), Some(_)) => 100, (None, None) => 200, (None, _) => 300, (Some(_), _) => 400 }; a + b + c + n.map_or(1000, |n| n.get() as u64 * 2000) + n.is_none() as u64 }
            let mut r = 0; for i in 0..2000usize { r = r * 7 % 1_000_003 + twice(v.get(i * 2), [None, Some(Ordering::Less), Some(Ordering::Equal), Some(Ordering::Greater)][i % 4], NonZeroU8::new((i % 5) as u8)); } t.p(r);
        }
        drops_after_loops => |t| {
            // Each guard counts in registers during the loop; its `drop` must see the last value, panics included.
            struct Count<'a>(&'a Cell<u64>, u64); impl Drop for Count<'_> { fn drop(&mut self) { self.0.set(self.0.get() * 10 + self.1); self.1 = 5; } }
            let seen = Cell::new(0); let v: Vec<u64> = (0..900).collect();
            fn go(seen: &Cell<u64>, v: &[u64], stop: u64) -> u64 { let mut c = Count(seen, 0); let mut out = Vec::new(); for x in v { c.1 += 1; if *x == stop { panic!("stop"); } if x % 3 == 0 { out.push(*x + c.1); } } out.iter().sum() }
            for stop in [0, 1, 500, 899, 2000] { seen.set(0); let mut r = 0; t.p(caught(|| r = go(&seen, &v, stop)) as u64); t.p(r); t.p(seen.get()); }
            // A new guard at each turn, moved or not.
            seen.set(0); for i in 0..600u64 { let mut c = Count(&seen, i); while c.1 % 4 != 0 { c.1 += 1; } if i % 2 == 0 { drop(c); } seen.set(seen.get() % 1_000_003); } t.p(seen.get());
            // Unsafe code can read what `drop` left.
            let mut m = std::mem::ManuallyDrop::new(Count(&seen, 1)); for i in 0..700 { m.1 += i; } unsafe { std::mem::ManuallyDrop::drop(&mut m); } t.p(m.1); t.p(seen.get());
            let mut u = std::mem::MaybeUninit::new(Count(&seen, 2)); unsafe { for _ in 0..50 { u.assume_init_mut().1 += 1; } std::ptr::drop_in_place(u.as_mut_ptr()); t.p(u.assume_init_ref().1); }
        }
        large_frames => |t| {
            // Small functions are copied into one that has a large array.
            let mut a = [1u64; 5000]; for (i, x) in a.iter_mut().enumerate() { *x += i as u64 * 3; } t.p(a.iter().sum()); t.p(a.iter().rev().take(9).sum());
        }
        byte_search => |t| {
            let mut s: Vec<u8> = (0..700u32).map(|i| b'a' + (i * i % 23) as u8).collect(); s[333] = b'\n'; s[699] = b'!';
            for from in [0, 1, 7, 333, 334, 690] { let s = &s[from..]; for b in [b'\n', b'!', b'z', b'e'] { t.p(memchr::memchr(b, s).map_or(999, |i| i as u64) * 1000 + memchr::memrchr(b, s).map_or(999, |i| i as u64)); } }
            t.p(memchr::memchr_iter(b'e', &s).count() as u64); t.p(memchr::memchr3(b'\n', b'!', b'?', &s).unwrap() as u64);
            t.p(memchr::memmem::find(&s, &s[401..430]).unwrap() as u64); t.p(memchr::memmem::find(&s, b"kaochbuan").is_none() as u64);
        }
        lock_asm => |t| { let mut x = 5u64; unsafe { std::arch::asm!("lock not qword ptr [{0}]", in(reg) &raw mut x, options(nostack, preserves_flags)); } t.p(x); }
        empty_asm => |t| { let mut x = 5u64; unsafe { std::arch::asm!("# {}", in(reg) &x, options(readonly, nostack)); std::arch::asm!("/* {0} */", inout(reg) x); } t.p(x); }
        alias_captures => |t| {
            type A = std::borrow::Cow<'static, str>;
            type R<T> = std::result::Result<T, u64>;
            fn go(u: &u64, v: Vec<u64>) -> u64 { let c = || { let n = A::Borrowed("abc"); *u + n.len() as u64 }; let d = move || { let r = R::Ok(v.len() as u64); r.unwrap() + v[0] }; c() * 100 + d() }
            t.p(go(&7, vec![5, 6]));
            let (mut n, base) = (0u64, 10u64);
            let mut add = |x: u64| { let k = if x > 1 { R::Err(x) } else { R::<u64>::Ok(1) }; match k { R::Ok(a) => n += a + base, R::Err(e) => n += e * base } };
            add(1); add(3); t.p(n);
            let all: Vec<u64> = (0..3).map(|i| { let e = A::Owned(format!("{}", i * 100)); e.len() as u64 + base }).collect(); for x in all { t.p(x); }
        }
        inherited_assoc => |t| {
            let v = vec![vec![1u64, 2], vec![], vec![3, 4, 5]];
            t.p(v.iter().flatten().find_map(|x| (*x > 3).then_some(*x * 10)).unwrap());
            for x in v.iter().flat_map(|w| w.iter().map(|x| x + 1)).filter_map(|x| (x % 2 == 0).then_some(x)) { t.p(x); }
            t.p(v.iter().flatten().try_fold(0u64, |a, x| a.checked_add(*x)).unwrap());
            t.p(v.iter().flatten().rev().take(2).sum()); t.p(v.iter().flatten().position(|x| *x == 4).unwrap() as u64);
            let mut f = v[2].iter().fuse(); t.p(f.try_fold(1u64, |a, x| if *x < 5 { Some(a * x) } else { None }).is_none() as u64); t.p(f.next().is_none() as u64);
            let r: Result<Vec<u64>, u64> = v.iter().flatten().map(|x| if *x == 9 { Err(*x) } else { Ok(*x) }).collect(); t.p(r.unwrap().len() as u64);
        }
        newline_after_macro => |t| {
            use std::fmt::Write;
            macro_rules! two { ($s:ident, $f:literal) => { writeln!($s, concat!("<", $f, ">")) } }
            let (mut s, x) = (String::new(), 5);
            writeln!(s, concat!("a", "{}"), 1).unwrap(); writeln!(s, r"b\n{x}").unwrap(); writeln!(s, r#""{}""#, 2).unwrap(); two!(s, "c").unwrap(); writeln!(s, stringify!(d e)).unwrap(); writeln!(s, concat!("{n}", "{}"), 7, n = 8).unwrap(); writeln!(s, "f{x}").unwrap(); writeln!(s).unwrap();
            t.p(s.len() as u64); t.p(s.lines().count() as u64); for l in s.lines() { t.p(l.bytes().fold(l.len() as u64, |h, b| h * 31 + b as u64)); }
        }
        const_as_argument => |t| {
            #[cfg(target_arch = "x86_64")]
            unsafe {
                use std::arch::x86_64::*;
                const K: i32 = 3;
                unsafe fn by<const N: i32>(a: __m128i) -> __m128i { unsafe { _mm_slli_si128(a, N) } }
                let a = _mm_set_epi32(4, 3, 2, 1);
                for v in [_mm_shuffle_epi32::<0b00_01_10_11>(a), _mm_shuffle_epi32(a, 2), _mm_shuffle_epi32(a, K * 8 + 1), _mm_slli_si128(a, K), _mm_srli_si128(a, K + 1), by::<5>(a), _mm_shufflelo_epi16(a, 27),
                    _mm_sad_epu8(_mm_set1_epi8(-3), _mm_setr_epi8(1, -2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16))] { let r: [u64; 2] = std::mem::transmute(v); t.p(r[0]); t.p(r[1]); }
            }
        }
    }
    asynchronous {
        simple => |t| {
            async fn one() -> u64 { 1 }
            async fn two(a: u64, b: u32) -> u64 { let x = one().await; later(2, ()).await; x + a + later(b, 5u64).await }
            for r in [run(one()), run(two(10, 0)), run(two(20, 3)), run(async { 4 }), run(async { let s = String::from("abc"); later(1, ()).await; s.len() as u64 })] { t.p(r.0); t.p(r.1); }
        }
        order => |t| {
            async fn f(a: D<'_>, _: D<'_>, (b, _): (D<'_>, D<'_>), t: &T) { let c = D(t, 5); t.p(20); later(1, ()).await; t.p(21); let _ = D(t, 6); let _d = D(t, 7); }
            fn g(a: D<'_>, _: D<'_>, (b, _): (D<'_>, D<'_>), t: &T) { let c = D(t, 5); t.p(20); t.p(21); let _ = D(t, 6); let _d = D(t, 7); }
            g(D(t, 1), D(t, 2), (D(t, 3), D(t, 4)), t); t.p(99);
            let x = f(D(t, 1), D(t, 2), (D(t, 3), D(t, 4)), t); t.p(30); run(x); t.p(31);
        }
        temporaries => |t| {
            async fn v(d: &D<'_>) -> u64 { later(1, ()).await; d.1 }
            run(async { t.p(v(&D(t, 1)).await); let x = v(&D(t, 2)).await + v(&D(t, 3)).await; t.p(x); match v(&D(t, 4)).await { n => t.p(n + 50) } if v(&D(t, 5)).await == 5 { t.p(60); } let r = &D(t, 6); later(1, ()).await; t.p(r.1 + 60); });
        }
        abandoned => |t| {
            abandon(t, async |t: &T| { let a = D(t, 1); later(1, ()).await; let b = (D(t, 2), D(t, 3)); later(1, ()).await; drop(b.0); let c = D(t, 4); later(2, ()).await; drop(a); later(1, ()).await; });
        }
        abandoned_nested => |t| {
            async fn inner(d: D<'_>, t: &T, n: u32) -> u64 { let e = D(t, d.1 + 10); later(n, ()).await; t.p(d.1 + 20); e.1 }
            abandon(t, async |t: &T| { let a = D(t, 1); let x = inner(D(t, 2), t, 2).await; t.p(x); let y = (D(t, 3), inner(D(t, 4), t, 1).await, D(t, 5)); let z = inner(mk(t, 6), t, 1); later(1, ()).await; z.await; });
        }
        abandoned_flow => |t| {
            for k in 0..3u64 { t.p(apart(|t| abandon(t, async |t: &T| {
                let v = vec![D(t, 1), D(t, 2), D(t, 3)];
                let keep = D(t, 4);
                for (i, d) in v.into_iter().enumerate() { if i as u64 == k { drop(d); later(1, ()).await; continue; } let s = Some(D(t, 10 + i as u64)); if let Some(x) = s && later(1, d.1 < 3).await { t.p(x.1); } else { break; } }
                let moved = if k == 1 { drop(keep); None } else { Some(keep) };
                later(1, ()).await;
                t.p(moved.map_or(0, |d| d.1));
            }))); }
        }
        not_started => |t| {
            async fn f(a: D<'_>, b: D<'_>) { drop(b); }
            let d = D(t, 3); let e = D(t, 4);
            { let x = f(D(t, 1), D(t, 2)); t.p(10); }
            { let y = async move { let _k = &d; }; t.p(11); let z = async { let _k = &e; }; t.p(12); }
            t.p(13);
        }
        panics => |t| {
            async fn bad(t: &T, at: u32) { let a = D(t, 1); if at == 0 { boom(t); } later(1, ()).await; let b = D(t, 2); if at == 1 { boom(t); } async { let c = D(t, 3); later(1, ()).await; if at == 2 { boom(t); } }.await; t.p(9); }
            for at in 0..4 { t.p(apart(|t| {
                let mut f = Box::pin(bad(t, at));
                for _ in 0..5 { let mut done = false; let p = caught(|| done = step(f.as_mut()).is_some()); t.p(100 + p as u64 * 10 + done as u64); }
                drop(f); t.p(200);
            })); }
        }
        panic_messages => |t| {
            fn text(f: impl FnOnce()) -> u64 { let e = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_err(); fnv(e.downcast_ref::<&str>().map(|s| s.to_string()).or(e.downcast_ref::<String>().cloned()).unwrap().as_bytes()) }
            let mut f = Box::pin(async { later(1, ()).await }); while step(f.as_mut()).is_none() {} t.p(text(|| { step(f.as_mut()); })); t.p(text(|| { step(f.as_mut()); }));
            let mut g = Box::pin(async { boom(t); }); t.p(text(|| { step(g.as_mut()); })); t.p(text(|| { step(g.as_mut()); }));
        }
        panic_in_drop => |t| {
            t.p(apart(|t| { let mut f = Box::pin(async { let a = D(t, 1); let b = Bomb(t, 2); let c = D(t, 3); later(3, ()).await; }); step(f.as_mut()); t.p(caught(|| drop(f)) as u64); }));
            t.p(apart(|t| { let mut f = Box::pin(async { let a = D(t, 1); async { let b = Bomb(t, 2); let c = D(t, 3); later(3, ()).await; }.await }); step(f.as_mut()); t.p(caught(|| drop(f)) as u64); }));
        }
        self_reference => |t| {
            async fn f(n: usize) -> u64 { let mut a = [1u64; 20]; let (x, y) = a.split_at_mut(n); let p = &raw const x[0] as usize; for i in 0..4 { x[i % n] += y[i]; later(1, ()).await; y[0] += x[0]; } let same = p == &raw const x[0] as usize; a.iter().sum::<u64>() * 2 + same as u64 }
            let mut v = vec![Box::pin(f(3)), Box::pin(f(5))]; for _ in 0..3 { for x in &mut v { t.p(step(x.as_mut()).is_none() as u64); } } v.reserve(100);
            for x in v { t.p(run(x).0); }
            let s = String::from("one two three"); t.p(run(async { let mut n = 0; for w in s.split(' ') { later(1, ()).await; n = n * 10 + w.len() as u64; } n }).0);
        }
        moved_before_start => |t| {
            async fn f(a: [u64; 10], d: D<'_>) -> u64 { let r = &a; later(1, ()).await; r.iter().sum::<u64>() + d.1 }
            let x = f([3; 10], D(t, 1)); let y = (1u8, x); let z = vec![y.1, f([4; 10], D(t, 2))]; for x in z { t.p(run(x).0); }
        }
        dynamic => |t| {
            fn go(n: u64) -> Pin<Box<dyn Future<Output = u64>>> { Box::pin(async move { if n == 0 { 0 } else { later(1, ()).await; n + go(n - 1).await } }) }
            let r = run(go(20)); t.p(r.0); t.p(r.1);
            let mut v: Vec<Pin<Box<dyn Future<Output = u64> + '_>>> = vec![Box::pin(async { let d = D(t, 1); later(2, 7).await }), Box::pin(later(1, 8)), Box::pin(std::future::ready(9))];
            while !v.is_empty() { v.retain_mut(|f| match step(f.as_mut()) { Some(x) => { t.p(x); false } None => true }); }
            let f: Pin<Box<dyn Future<Output = u64> + '_>> = Box::pin(async { let d = D(t, 2); later(2, 7).await }); drop(f); t.p(50);
        }
        recursive => |t| {
            async fn fib(n: u64) -> u64 { if n < 2 { later(1, ()).await; n } else { Box::pin(fib(n - 1)).await + Box::pin(fib(n - 2)).await } }
            let r = run(fib(12)); t.p(r.0); t.p(r.1);
        }
        sizes => |t| {
            async fn leaf(n: u32) -> u64 { let b = [n as u8; 100]; later(n, ()).await; b.iter().map(|x| *x as u64).sum() }
            async fn a(n: u32) -> u64 { leaf(n).await + leaf(n + 1).await }
            async fn b(n: u32) -> u64 { a(n).await + a(n + 1).await }
            async fn c(n: u32) -> u64 { b(n).await + b(n + 1).await }
            let f = c(1); let g: Box<dyn Future<Output = u64>> = Box::new(c(1));
            t.p((size_of_val(&f) == size_of_val(&*g)) as u64); t.p((align_of_val(&f) == align_of_val(&*g)) as u64);
            // Futures awaited one after the other share their place: otherwise, eight leaves.
            t.p((size_of_val(&f) < 400) as u64); t.p(run(f).0);
            #[repr(align(64))] struct Big(u8); let h = async { let b = Big(3); later(1, ()).await; (&raw const b as usize % 64) as u64 + b.0 as u64 }; t.p((align_of_val(&h) >= 64) as u64); t.p(run(h).0);
        }
        flow => |t| {
            async fn q(x: u64) -> Result<u64, u8> { later(1, ()).await; let v = later(1, fails(x)).await?; Ok(v * 2) }
            t.p(run(q(3)).0.unwrap()); t.p(run(q(9)).0.unwrap_err() as u64);
            let r = run(async {
                let mut v = vec![1u64, 2, 3]; let i = 1usize; v[later(1, i).await] += later(1, 5).await; v[0] = later(1, 9).await;
                let p = Rr { a: later(1, 1u8).await, b: 2, c: later(0, 3u16).await, d: v[1], e: 5 };
                let mut n = 0; while later(1, n < 4).await { n += 1; if n == 2 { continue; } if n == 3 && later(1, true).await { break; } }
                let s = 'a: { if later(1, n == 3).await { break 'a 40; } 41 };
                let m = match later(1, Some(n)).await { Some(x) if later(1, x > 5).await => 1, Some(x) if later(1, x > 2).await => 2, _ => 3 };
                let l = later(1, false).await && later(1, true).await || later(1, true).await;
                if m == 7 { return 0; }
                v.iter().sum::<u64>() + p.a as u64 + p.d * 100 + s * 1000 + m * 100_000 + l as u64 * 1_000_000
            }); t.p(r.0); t.p(r.1);
            async fn early(t: &T, k: u64) -> u64 { let a = D(t, 1); if k == 0 { return later(1, 3).await; } let b = D(t, 2); later(1, ()).await; if k == 1 { return 4; } drop(a); 5 }
            for k in 0..3 { t.p(run(early(t, k)).0); }
        }
        joined => |t| {
            async fn join<A: Future, B: Future>(a: A, b: B) -> (A::Output, B::Output) { let (mut a, mut b) = (pin!(a), pin!(b)); let (mut x, mut y) = (None, None); std::future::poll_fn(|cx| { if x.is_none() && let Poll::Ready(v) = a.as_mut().poll(cx) { x = Some(v); } if y.is_none() && let Poll::Ready(v) = b.as_mut().poll(cx) { y = Some(v); } if x.is_some() && y.is_some() { Poll::Ready(()) } else { Poll::Pending } }).await; (x.unwrap(), y.unwrap()) }
            async fn first<'a>(t: &'a T, n: u32, d: u64) -> D<'a> { let _g = D(t, d + 50); later(n, ()).await; D(t, d) }
            let ((a, b), n) = run(join(first(t, 3, 1), join(first(t, 1, 2), first(t, 2, 3)))); t.p(n); t.p(a.1 * 100 + b.0.1 * 10 + b.1.1);
            async fn select<'a>(a: impl Future<Output = D<'a>>, b: impl Future<Output = D<'a>>) -> D<'a> { let (mut a, mut b) = (pin!(a), pin!(b)); std::future::poll_fn(move |cx| match a.as_mut().poll(cx) { Poll::Pending => b.as_mut().poll(cx), r => r }).await }
            t.p(90); let r = run(select(first(t, 5, 4), first(t, 2, 5))); t.p(r.0.1); t.p(r.1);
        }
        traits => |t| {
            trait Service { async fn call(&self, x: u64) -> u64; fn twice(&self, x: u64) -> impl Future<Output = u64> { async move { self.call(self.call(x).await).await } } }
            struct Add(u64); impl Service for Add { async fn call(&self, x: u64) -> u64 { later(1, ()).await; x + self.0 } }
            struct Mul<S>(S, u64); impl<S: Service> Service for Mul<S> { async fn call(&self, x: u64) -> u64 { self.0.call(x).await * self.1 } fn twice(&self, x: u64) -> impl Future<Output = u64> { later(2, x) } }
            async fn use_it(s: impl Service) -> u64 { s.call(1).await * 1000 + s.twice(2).await }
            t.p(run(use_it(Add(3))).0); t.p(run(use_it(Mul(Add(4), 5))).0);
            struct Wait(u32); impl IntoFuture for Wait { type Output = u64; type IntoFuture = Later<u64>; fn into_future(self) -> Later<u64> { later(self.0, 77) } } let r = run(async { Wait(3).await }); t.p(r.0 + r.1);
        }
        held => |t| {
            // No capture to drop, but the future keeps a value that needs it.
            enum Stage<F: Future> { Run(F), Done(F::Output), Gone }
            async fn f(t: &T) -> u64 { let d = D(t, 1); later(2, ()).await; d.1 }
            for n in 0..4 { let mut s = Stage::Run(f(t)); for _ in 0..n { if let Stage::Run(f) = &mut s { if let Some(v) = step(unsafe { Pin::new_unchecked(f) }) { s = Stage::Done(v); } } } t.p(match &s { Stage::Run(_) => 10, Stage::Done(v) => 20 + v, Stage::Gone => 30 }); s = Stage::Gone; t.p(40); }
            let mut o = Some(f(t)); step(unsafe { Pin::new_unchecked(o.as_mut().unwrap()) }); t.p(std::mem::needs_drop::<u8>() as u64); o = None; t.p(41);
        }
        closures => |t| {
            async fn thrice(f: impl AsyncFn(u64) -> u64) -> u64 { f(1).await + f(2).await * 10 + f(3).await * 100 }
            async fn muts(mut f: impl AsyncFnMut(u64)) { f(1).await; f(2).await; }
            async fn once(f: impl AsyncFnOnce(u64) -> u64) -> u64 { f(5).await }
            async fn plain(x: u64) -> u64 { later(1, x + 1).await }
            let k = 7; let s = String::from("abcd");
            t.p(run(thrice(async |x| { later(1, ()).await; x * k + s.len() as u64 })).0); t.p(run(thrice(plain)).0); t.p(run(thrice(|x| later(1, x))).0);
            let mut v = vec![]; run(muts(async |x| { v.push(x); later(1, ()).await; v.push(x * 10); })); t.p(v.iter().fold(0, |h, x| h * 100 + x));
            let d = D(t, 1); t.p(run(once(async move |x| { let d = d; later(1, ()).await; d.1 + x })).0);
            let e = D(t, 2); t.p(run(once(async move |x| { later(1, ()).await; e.1 + x })).0);
            let g = D(t, 3); let p = (D(t, 4), 9); let c = async |x: u64| { later(1, ()).await; g.1 + p.1 + x }; t.p(run(c(1)).0); t.p(run(once(&c)).0); t.p(run(once(c)).0);
        }
        many => |t| {
            async fn work(id: u64, n: u32) -> u64 { let mut s = id; for i in 0..n { s = s.wrapping_mul(31).wrapping_add(later(i % 3, i as u64).await); } s }
            let mut v: Vec<_> = (0..200).map(|i| Some(Box::pin(work(i, i as u32 % 17 + 40)))).collect(); let (mut h, mut left) = (0u64, v.len());
            while left > 0 { for f in &mut v { if let Some(x) = f && let Some(r) = step(x.as_mut()) { h = h.wrapping_mul(1_000_003).wrapping_add(r); *f = None; left -= 1; } } } t.p(h);
        }
    }
}

/// Seen from `core`, each of these types can only be compared to itself.
mod foreign {
    pub struct V(pub u64);
    macro_rules! all {
        ($($x:ident)*) => { $(
            impl PartialEq<V> for $x {
                fn eq(&self, v: &V) -> bool {
                    *self as u64 == v.0
                }
            }
            impl PartialOrd<V> for $x {
                fn partial_cmp(&self, v: &V) -> Option<std::cmp::Ordering> {
                    (*self as u64).partial_cmp(&v.0)
                }
            }
        )* };
    }
    all!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64);
}

/// Struct and field restricted to two different modules: the constructor follows the narrower one.
mod outer {
    pub mod inner {
        mod deep {
            pub(in super::super) struct Count(pub(super) u64);
            impl Count {
                pub fn get(&self) -> u64 {
                    self.0
                }
            }
        }
        pub(super) use deep::Count;
        pub fn direct(n: u64) -> u64 {
            let Count(x) = Count(n);
            Count(x + 1).get()
        }
        pub fn mapped(n: u64) -> u64 {
            [n, n].map(Count).iter().map(Count::get).sum()
        }
    }
}

/// A name that a module declares itself hides the one that a `*` brings, also for those who import it from there. A
/// `derive` makes it appear after the others.
mod names {
    mod low {
        pub struct Name;
        impl Name {
            pub fn get(&self) -> u64 {
                1
            }
        }
        pub fn value() -> u64 {
            10
        }
    }
    mod middle {
        pub use super::low::*;
        #[derive(Clone, Default)]
        pub struct Name;
        impl Name {
            pub fn get(&self) -> u64 {
                2
            }
        }
        #[inline]
        pub fn value() -> u64 {
            20
        }
    }
    mod top {
        pub use super::middle::*;
    }
    pub fn seen() -> u64 {
        top::Name::default().get() + top::value()
    }
    pub fn by_name() -> u64 {
        use top::{Name, value};
        Name::default().get() + value()
    }
}

/// An implementation that only an argument of the trait ties to its block.
mod block_impls {
    trait Same<T> {
        fn same(&self, o: &T) -> bool;
    }
    trait Go {
        fn go(&self) -> u64;
    }
    fn check<A: Same<B>, B>(a: &A, b: &B) -> bool {
        a.same(b)
    }
    pub fn found() -> u64 {
        struct S;
        const _: () = {
            struct Key<'a>(u8, &'a str);
            impl<'a> Same<Key<'a>> for (u8, String) {
                fn same(&self, o: &Key<'a>) -> bool {
                    self.0 == o.0 && self.1 == o.1
                }
            }
            impl Go for S {
                fn go(&self) -> u64 {
                    let a = (1u8, "x".to_string());
                    check(&a, &Key(1, "x")) as u64 * 2 + check(&a, &Key(1, "y")) as u64
                }
            }
        };
        S.go()
    }
}

/// `impl Trait` of a method, called from the default method of a trait with a lifetime.
mod opaque {
    pub trait Items<'a> {
        type Item: Copy + Into<u64>;
        fn items(&self) -> impl ExactSizeIterator<Item = Self::Item> + '_;
    }
    pub trait Total<'a>: Items<'a> {
        fn total(&self) -> u64 {
            self.items().len() as u64 * 100 + self.items().map(Into::into).sum::<u64>()
        }
    }
    pub struct Bag<'s> {
        pub v: Vec<u32>,
        pub s: &'s str,
    }
    impl<'s> Items<'s> for Bag<'s> {
        type Item = u32;
        fn items(&self) -> impl ExactSizeIterator<Item = u32> + '_ {
            self.v.iter().copied()
        }
    }
    impl<'s> Total<'s> for Bag<'s> {}
}
