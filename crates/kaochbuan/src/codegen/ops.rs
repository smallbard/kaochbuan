//! Operations without jump or call, on a frame of the native memory. Used by the interpreter, and by the machine code for what
//! it does not translate.
use crate::{
    Res,
    codegen::{bytecode::*, values::*},
    il::Un,
};

/// Instruction without jump or call.
#[inline(always)]
pub unsafe fn pure(op: &Op<'_>, base: *mut u8) {
    unsafe {
        match op {
            Op::Copy { d, s, n } => {
                let d = lp(d, base).0;
                match s {
                    Val::P(s) => std::ptr::copy(lp(s, base).0, d, *n),
                    Val::C(c) => std::ptr::copy(c as *const Bits as *const u8, d, (*n).min(16)),
                    Val::M(p) => std::ptr::copy(*p, d, *n),
                }
            }
            Op::Addr { d, p, fat } => {
                let (a, m) = lp(p, base);
                let d = lp(d, base).0 as *mut usize;
                d.write_unaligned(a as usize);
                if *fat {
                    d.add(1).write_unaligned(m);
                }
            }
            Op::Bin { op, t, u, d, a, b } => {
                let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                let (v, _) = arith(*op, *t, x, y, *u);
                wr(lp(d, base).0, v, if op.is_cmp() { 1 } else { t.size });
            }
            Op::Checked { op, t, u, d, f, a, b } => {
                let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                let (v, o) = arith(*op, *t, x, y, *u);
                wr(lp(d, base).0, v, t.size);
                *lp(f, base).0 = o as u8;
            }
            Op::BytesEq { d, a, b, len } => {
                let n = if len.is_some() { 8 } else { 16 };
                let (x, y) = (rd(a, base, n), rd(b, base, n));
                let (nx, ny) = len.map_or(((x >> 64) as usize, (y >> 64) as usize), |l| (l, l));
                let eq = nx == ny
                    && std::slice::from_raw_parts(x as u64 as *const u8, nx)
                        == std::slice::from_raw_parts(y as u64 as *const u8, ny);
                *lp(d, base).0 = eq as u8;
            }
            Op::Un { op, t, d, a } => {
                let x = rd(a, base, t.size.max(1));
                let v = match (op, t.kind, t.size) {
                    (_, _, 0) => x ^ 1,
                    (Un::Not, ..) => !x,
                    (Un::Neg, Kind::F, n) => x ^ (1u128 << (n as u32 * 8 - 1)),
                    (Un::Neg, ..) => x.wrapping_neg(),
                };
                wr(lp(d, base).0, v, t.size.max(1));
            }
            Op::Conv { from, to, d, a } => {
                let x = rd(a, base, from.size);
                wr(lp(d, base).0, convert(*from, *to, x), to.size);
            }
            Op::Fatten { d, s, meta } => {
                let p = rd(s, base, 8) as usize;
                let d = lp(d, base).0 as *mut usize;
                d.write_unaligned(p);
                d.add(1).write_unaligned(*meta);
            }
            Op::Repeat { d, s, n, count } => {
                let d = lp(d, base).0;
                let mut c = 0;
                let s = src(s, base, &mut c);
                if *n == 1 {
                    std::ptr::write_bytes(d, *s, *count);
                } else {
                    for i in 0..*count {
                        std::ptr::copy(s, d.add(i * n), *n);
                    }
                }
            }
            Op::SetTag { d, tag, variant } => set_tag(lp(d, base).0, tag, *variant),
            Op::Variant { d, p, tag, discr, size } => {
                let v = get_variant(lp(p, base).0, tag);
                wr(
                    lp(d, base).0,
                    match discr {
                        Some(t) => t[v as usize],
                        None => v as u128,
                    },
                    *size,
                );
            }
            Op::Load { d, p, n } => {
                atomic_load(rd(p, base, 8) as usize as *const u8, lp(d, base).0, *n);
            }
            Op::Store { p, s, n } => {
                let mut c = 0;
                atomic_store(rd(p, base, 8) as usize as *mut u8, src(s, base, &mut c), *n);
            }
            Op::Len { d, p, fixed } => {
                let n = match fixed {
                    Some(n) => *n,
                    None => lp(p, base).1,
                };
                (lp(d, base).0 as *mut usize).write_unaligned(n);
            }
            _ => unreachable!("control instruction"),
        }
    }
}
/// Calls a native function with arguments of the frame.
#[inline(always)]
pub unsafe fn native(f: &NativeFn, args: &[Val], d: &Lp, base: *mut u8) -> Res<()> {
    unsafe {
        let mut c = [0u128; 16];
        let mut p = [std::ptr::null_mut::<u8>(); 16];
        for (i, v) in args.iter().enumerate() {
            p[i] = src(v, base, &mut c[i]) as *mut u8;
        }
        f(&p, lp(d, base).0)
    }
}
/// Address and metadata of a place.
#[inline(always)]
pub unsafe fn lp(p: &Lp, base: *mut u8) -> (*mut u8, usize) {
    unsafe {
        let (mut a, mut m) = (base.add(p.base as usize), 0usize);
        for s in p.steps.iter() {
            match *s {
                Step::Off(o) => a = a.wrapping_add(o),
                Step::Deref => a = (a as *const *mut u8).read_unaligned(),
                Step::DerefFat => {
                    m = (a as *const usize).add(1).read_unaligned();
                    a = (a as *const *mut u8).read_unaligned();
                }
                Step::Index { local, stride } => {
                    a = a
                        .wrapping_add((base.add(local as usize) as *const usize).read_unaligned().wrapping_mul(stride));
                }
                Step::FromEnd { offset, stride } => a = a.wrapping_add((m - offset) * stride),
                Step::Sub { from, cut, stride } => {
                    a = a.wrapping_add(from * stride);
                    m -= cut;
                }
                Step::DynOff(o) => a = a.wrapping_add(o.next_multiple_of((*(m as *const VTable<'_>)).align)),
            }
        }
        (a, m)
    }
}
#[inline(always)]
pub unsafe fn src(v: &Val, base: *mut u8, c: &mut u128) -> *const u8 {
    match v {
        Val::P(p) => unsafe { lp(p, base).0 },
        Val::C(x) => {
            *c = x.get();
            c as *const u128 as *const u8
        }
        Val::M(p) => *p,
    }
}
#[inline(always)]
pub unsafe fn rd(v: &Val, base: *mut u8, n: u8) -> u128 {
    match v {
        Val::C(c) => c.get(),
        Val::P(p) => unsafe { load(lp(p, base).0, n) },
        Val::M(p) => unsafe { load(*p, n) },
    }
}
