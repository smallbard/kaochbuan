//! SIMD intrinsics, element by element. The machine code does the most common ones itself (`jit::vectors`).
use std::rc::Rc;

use hir_ty::next_solver::{Ty, TyKind};
use rustc_abi::{BackendRepr, Primitive};
use rustc_type_ir::inherent::IntoKind;

use crate::{
    Res, bail,
    codegen::{
        bytecode::{Direct, NativeFn, Simd},
        values::{Kind, Num, arith, convert, load, sext, trunc, wr},
    },
    il::{Bin, ty::Cx},
};

fn lanes<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<(Num, usize)> {
    let l = cx.layout(t)?;
    let dl = cx.db.target_data_layout_or_default(cx.env.krate);
    let BackendRepr::SimdVector { element, count } = &l.backend_repr else {
        // Masks and index tables: ordinary arrays.
        if let TyKind::Array(e, n) = t.kind() {
            return Ok((crate::codegen::generate::num(cx, e)?, cx.len(n)? as usize));
        }
        bail!("vector expected: {t:?}")
    };
    let kind = match element.primitive() {
        Primitive::Float(_) => Kind::F,
        Primitive::Int(_, true) => Kind::I,
        _ => Kind::U,
    };
    Ok((Num { kind, size: element.size(dl).bytes() as u8 }, *count as usize))
}

pub fn native<'db>(cx: &Cx<'db>, name: &str, tys: &[Ty<'db>], ret: Ty<'db>) -> Res<Option<NativeFn>> {
    let Some(op) = name.strip_prefix("simd_") else { return Ok(None) };
    let at = |p: *mut u8, i: usize, n: Num| unsafe { p.add(i * n.size as usize) };
    let zip = |f: Box<dyn Fn(u128, u128) -> u128>| -> Res<NativeFn> {
        let ((t, n), (r, _)) = (lanes(cx, tys[0])?, lanes(cx, ret)?);
        Ok(Rc::new(move |a, d| unsafe {
            for i in 0..n {
                wr(at(d, i, r), f(load(at(a[0], i, t), t.size), load(at(a[1], i, t), t.size)), r.size);
            }
            Ok(())
        }))
    };
    let two = |b: Bin| -> Res<NativeFn> {
        let t = lanes(cx, tys[0])?.0;
        zip(Box::new(move |x, y| {
            let v = arith(b, t, x, y, t).0;
            if b.is_cmp() { if v != 0 { u128::MAX } else { 0 } } else { v }
        }))
    };
    let map = |f: Box<dyn Fn(u128) -> u128>| -> Res<NativeFn> {
        let ((t, n), (r, _)) = (lanes(cx, tys[0])?, lanes(cx, ret)?);
        Ok(Rc::new(move |a, d| unsafe {
            for i in 0..n {
                wr(at(d, i, r), f(load(at(a[0], i, t), t.size)), r.size);
            }
            Ok(())
        }))
    };
    let reduce = |f: Box<dyn Fn(u128, u128) -> u128>, start: Option<u128>| -> Res<NativeFn> {
        let (t, n) = lanes(cx, tys[0])?;
        let r = cx.size(ret)? as u8;
        Ok(Rc::new(move |a, d| unsafe {
            let mut v = start.unwrap_or_else(|| load(a[0], t.size));
            for i in start.is_none() as usize..n {
                v = f(v, load(at(a[0], i, t), t.size));
            }
            wr(d, v, r);
            Ok(())
        }))
    };
    let float = |f: fn(f64) -> f64| -> Res<NativeFn> {
        let t = lanes(cx, tys[0])?.0;
        map(Box::new(move |x| {
            if t.size == 4 {
                (f(f32::from_bits(x as u32) as f64) as f32).to_bits() as u128
            } else {
                f(f64::from_bits(x as u64)).to_bits() as u128
            }
        }))
    };
    let pick = |b: Bin| -> Res<Box<dyn Fn(u128, u128) -> u128>> {
        let t = lanes(cx, tys[0])?.0;
        Ok(Box::new(move |x, y| if arith(b, t, x, y, t).0 != 0 { x } else { y }))
    };
    Ok(Some(match op {
        "splat" => {
            let (t, n) = lanes(cx, ret)?;
            Rc::new(move |a, d| unsafe {
                for i in 0..n {
                    std::ptr::copy(a[0], at(d, i, t), t.size as usize);
                }
                Ok(())
            })
        }
        "add" => two(Bin::Add)?,
        "sub" => two(Bin::Sub)?,
        "mul" => two(Bin::Mul)?,
        "div" => two(Bin::Div)?,
        "rem" => two(Bin::Rem)?,
        "shl" => two(Bin::Shl)?,
        "shr" => two(Bin::Shr)?,
        "and" => two(Bin::And)?,
        "or" => two(Bin::Or)?,
        "xor" => two(Bin::Xor)?,
        "eq" => two(Bin::Eq)?,
        "ne" => two(Bin::Ne)?,
        "lt" => two(Bin::Lt)?,
        "le" => two(Bin::Le)?,
        "gt" => two(Bin::Gt)?,
        "ge" => two(Bin::Ge)?,
        "saturating_add" | "saturating_sub" => {
            let (t, b) = (lanes(cx, tys[0])?.0, if op.ends_with("add") { Bin::Add } else { Bin::Sub });
            let top = 1u128 << (t.size as u32 * 8 - 1);
            zip(Box::new(move |x, y| match (arith(b, t, x, y, t), t.kind) {
                ((v, false), _) => v,
                (_, Kind::I) => {
                    if sext(x, t.size) < 0 {
                        top
                    } else {
                        top - 1
                    }
                }
                _ => {
                    if b == Bin::Add {
                        u128::MAX
                    } else {
                        0
                    }
                }
            }))?
        }
        "neg" => {
            let t = lanes(cx, tys[0])?.0;
            map(Box::new(move |x| if t.kind == Kind::F { x ^ 1 << (t.size as u32 * 8 - 1) } else { x.wrapping_neg() }))?
        }
        "cast" | "as" | "cast_ptr" => {
            let (f, t) = (lanes(cx, tys[0])?.0, lanes(cx, ret)?.0);
            map(Box::new(move |x| convert(f, t, x)))?
        }
        "fabs" => float(f64::abs)?,
        "fsqrt" => float(f64::sqrt)?,
        "ceil" => float(f64::ceil)?,
        "floor" => float(f64::floor)?,
        "trunc" => float(f64::trunc)?,
        "round" => float(f64::round)?,
        "bitmask" => {
            let ((t, n), r) = (lanes(cx, tys[0])?, cx.size(ret)?);
            Rc::new(move |a, d| unsafe {
                std::ptr::write_bytes(d, 0, r);
                for i in 0..n {
                    if load(at(a[0], i, t), t.size) >> (t.size as u32 * 8 - 1) & 1 != 0 {
                        *d.add(i / 8) |= 1 << (i % 8);
                    }
                }
                Ok(())
            })
        }
        "select" => {
            let ((m, n), (t, _)) = (lanes(cx, tys[0])?, lanes(cx, ret)?);
            Rc::new(move |a, d| unsafe {
                for i in 0..n {
                    let s = if load(at(a[0], i, m), m.size) != 0 { a[1] } else { a[2] };
                    std::ptr::copy(at(s, i, t), at(d, i, t), t.size as usize);
                }
                Ok(())
            })
        }
        "select_bitmask" => {
            let (t, n) = lanes(cx, ret)?;
            Rc::new(move |a, d| unsafe {
                for i in 0..n {
                    let s = if *a[0].add(i / 8) >> (i % 8) & 1 != 0 { a[1] } else { a[2] };
                    std::ptr::copy(at(s, i, t), at(d, i, t), t.size as usize);
                }
                Ok(())
            })
        }
        "shuffle" => {
            let ((t, n), (ix, m)) = (lanes(cx, tys[0])?, lanes(cx, tys[2])?);
            Rc::new(move |a, d| unsafe {
                for i in 0..m {
                    let k = load(at(a[2], i, ix), ix.size) as usize;
                    std::ptr::copy(
                        if k < n { at(a[0], k, t) } else { at(a[1], k - n, t) },
                        at(d, i, t),
                        t.size as usize,
                    );
                }
                Ok(())
            })
        }
        "insert" | "insert_dyn" => {
            let ((t, _), n) = (lanes(cx, tys[0])?, cx.size(ret)?);
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(a[0], d, n);
                std::ptr::copy(a[2], at(d, (a[1] as *const u32).read_unaligned() as usize, t), t.size as usize);
                Ok(())
            })
        }
        "extract" | "extract_dyn" => {
            let (t, _) = lanes(cx, tys[0])?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(at(a[0], (a[1] as *const u32).read_unaligned() as usize, t), d, t.size as usize);
                Ok(())
            })
        }
        "reduce_and" => reduce(Box::new(|x, y| x & y), None)?,
        "reduce_or" => reduce(Box::new(|x, y| x | y), None)?,
        "reduce_xor" => reduce(Box::new(|x, y| x ^ y), None)?,
        "reduce_max" => reduce(pick(Bin::Gt)?, None)?,
        "reduce_min" => reduce(pick(Bin::Lt)?, None)?,
        "reduce_all" | "reduce_any" => {
            let ((t, n), all) = (lanes(cx, tys[0])?, op == "reduce_all");
            Rc::new(move |a, d| unsafe {
                let mut l = (0..n).map(|i| load(at(a[0], i, t), t.size) != 0);
                *d = if all { l.all(|b| b) } else { l.any(|b| b) } as u8;
                Ok(())
            })
        }
        "reduce_add_ordered" | "reduce_add_unordered" | "reduce_mul_ordered" | "reduce_mul_unordered" => {
            let ((t, n), b, ordered) =
                (lanes(cx, tys[0])?, if op.contains("add") { Bin::Add } else { Bin::Mul }, op.ends_with("_ordered"));
            Rc::new(move |a, d| unsafe {
                let mut v = if ordered { load(a[1], t.size) } else { load(a[0], t.size) };
                for i in !ordered as usize..n {
                    v = trunc(arith(b, t, v, load(at(a[0], i, t), t.size), t).0, t.size);
                }
                wr(d, v, t.size);
                Ok(())
            })
        }
        _ => return Ok(None),
    }))
}

/// The operations that the machine code does itself, on vectors of 16 bytes only.
pub fn direct<'db>(cx: &Cx<'db>, name: &str, tys: &[Ty<'db>], ret: Ty<'db>) -> Res<Option<Direct>> {
    let Some(op) = name.strip_prefix("simd_") else { return Ok(None) };
    let op = match op {
        "splat" => Simd::Splat,
        "add" => Simd::Bin(Bin::Add),
        "sub" => Simd::Bin(Bin::Sub),
        "mul" => Simd::Bin(Bin::Mul),
        "div" => Simd::Bin(Bin::Div),
        "shl" => Simd::Bin(Bin::Shl),
        "shr" => Simd::Bin(Bin::Shr),
        "and" => Simd::Bin(Bin::And),
        "or" => Simd::Bin(Bin::Or),
        "xor" => Simd::Bin(Bin::Xor),
        "eq" => Simd::Bin(Bin::Eq),
        "ne" => Simd::Bin(Bin::Ne),
        "lt" => Simd::Bin(Bin::Lt),
        "le" => Simd::Bin(Bin::Le),
        "gt" => Simd::Bin(Bin::Gt),
        "ge" => Simd::Bin(Bin::Ge),
        "saturating_add" => Simd::Saturating(Bin::Add),
        "saturating_sub" => Simd::Saturating(Bin::Sub),
        "neg" => Simd::Neg,
        "bitmask" => Simd::Bitmask,
        "select" => Simd::Select,
        "shuffle" => Simd::Shuffle,
        "extract" | "extract_dyn" => Simd::Extract,
        "insert" | "insert_dyn" => Simd::Insert,
        "reduce_any" => Simd::Any,
        "reduce_all" => Simd::All,
        "cast" | "as" => Simd::Same,
        _ => return Ok(None),
    };
    // The lanes of the result, where the operands do not give them.
    let (t, n) = lanes(cx, if matches!(op, Simd::Splat | Simd::Select) { ret } else { tys[0] })?;
    let (int, size) = (matches!(t.kind, Kind::U | Kind::I), t.size);
    let known = matches!(size, 1 | 2 | 4 | 8)
        && size as usize * n == 16
        && match op {
            // The processor does not multiply bytes, nor shift them.
            Simd::Bin(Bin::Mul | Bin::Shl | Bin::Shr) if int => size != 1,
            Simd::Bin(Bin::Div) => !int,
            Simd::Bin(Bin::Add | Bin::Sub | Bin::Mul) => true,
            Simd::Bin(_) | Simd::Any | Simd::All | Simd::Bitmask => int,
            Simd::Saturating(_) => int && size <= 2,
            Simd::Select => lanes(cx, tys[0])?.0.size == size,
            Simd::Same => {
                let (r, m) = lanes(cx, ret)?;
                int && matches!(r.kind, Kind::U | Kind::I) && r.size == size && m == n
            }
            _ => true,
        };
    Ok(known.then_some(Direct::Simd(op, t)))
}

/// SSE instructions that `core::arch` cannot describe otherwise: the VM's binary has them too.
pub fn sse(name: &str) -> Option<NativeFn> {
    use std::arch::x86_64::*;
    // Read, operation and write of a vector.
    macro_rules! ints {
        ($f:ident) => {
            Rc::new(|a, d| unsafe {
                _mm_storeu_si128(d as *mut _, $f(_mm_loadu_si128(a[0] as *const _), _mm_loadu_si128(a[1] as *const _)));
                Ok(())
            })
        };
    }
    macro_rules! singles {
        ($f:ident) => {
            Rc::new(|a, d| unsafe {
                _mm_storeu_ps(d as *mut _, $f(_mm_loadu_ps(a[0] as *const _), _mm_loadu_ps(a[1] as *const _)));
                Ok(())
            })
        };
    }
    macro_rules! doubles {
        ($f:ident) => {
            Rc::new(|a, d| unsafe {
                _mm_storeu_pd(d as *mut _, $f(_mm_loadu_pd(a[0] as *const _), _mm_loadu_pd(a[1] as *const _)));
                Ok(())
            })
        };
    }
    macro_rules! single {
        ($f:ident as $t:ty) => {
            Rc::new(|a, d| unsafe {
                (d as *mut $t).write_unaligned($f(_mm_loadu_ps(a[0] as *const _)));
                Ok(())
            })
        };
    }
    macro_rules! double {
        ($f:ident as $t:ty) => {
            Rc::new(|a, d| unsafe {
                (d as *mut $t).write_unaligned($f(_mm_loadu_pd(a[0] as *const _)));
                Ok(())
            })
        };
    }
    macro_rules! plain {
        ($f:ident) => {
            Rc::new(|_, _| {
                #[allow(unused_unsafe, reason = "some of these intrinsics are safe")]
                unsafe {
                    $f()
                };
                Ok(())
            })
        };
    }
    let (set, op) = name.strip_prefix("llvm.x86.")?.split_once('.')?;
    Some(match (set, op) {
        ("sse", "sfence") => plain!(_mm_sfence),
        ("sse2", "lfence") => plain!(_mm_lfence),
        ("sse2", "mfence") => plain!(_mm_mfence),
        ("sse2", "pause") => plain!(_mm_pause),
        ("sse", "min.ps") => singles!(_mm_min_ps),
        ("sse", "max.ps") => singles!(_mm_max_ps),
        ("sse", "min.ss") => singles!(_mm_min_ss),
        ("sse", "max.ss") => singles!(_mm_max_ss),
        ("sse2", "min.pd") => doubles!(_mm_min_pd),
        ("sse2", "max.pd") => doubles!(_mm_max_pd),
        ("sse2", "min.sd") => doubles!(_mm_min_sd),
        ("sse2", "max.sd") => doubles!(_mm_max_sd),
        ("sse", "cvtss2si") => single!(_mm_cvtss_si32 as i32),
        ("sse", "cvttss2si") => single!(_mm_cvttss_si32 as i32),
        ("sse", "cvtss2si64") => single!(_mm_cvtss_si64 as i64),
        ("sse", "cvttss2si64") => single!(_mm_cvttss_si64 as i64),
        ("sse2", "cvtsd2si") => double!(_mm_cvtsd_si32 as i32),
        ("sse2", "cvttsd2si") => double!(_mm_cvttsd_si32 as i32),
        ("sse2", "cvtsd2si64") => double!(_mm_cvtsd_si64 as i64),
        ("sse2", "cvttsd2si64") => double!(_mm_cvttsd_si64 as i64),
        ("sse2", "cvtps2dq") => single!(_mm_cvtps_epi32 as __m128i),
        ("sse2", "cvttps2dq") => single!(_mm_cvttps_epi32 as __m128i),
        ("sse2", "cvtpd2dq") => double!(_mm_cvtpd_epi32 as __m128i),
        ("sse2", "cvttpd2dq") => double!(_mm_cvttpd_epi32 as __m128i),
        ("sse2", "packssdw.128") => ints!(_mm_packs_epi32),
        ("sse2", "packsswb.128") => ints!(_mm_packs_epi16),
        ("sse2", "packuswb.128") => ints!(_mm_packus_epi16),
        ("sse2", "pavg.b") => ints!(_mm_avg_epu8),
        ("sse2", "pavg.w") => ints!(_mm_avg_epu16),
        ("sse2", "psad.bw") => ints!(_mm_sad_epu8),
        ("sse2", "pmadd.wd") => ints!(_mm_madd_epi16),
        ("sse2", "pmulh.w") => ints!(_mm_mulhi_epi16),
        ("sse2", "pmulhu.w") => ints!(_mm_mulhi_epu16),
        ("sse2", "psll.w") => ints!(_mm_sll_epi16),
        ("sse2", "psll.d") => ints!(_mm_sll_epi32),
        ("sse2", "psll.q") => ints!(_mm_sll_epi64),
        ("sse2", "psrl.w") => ints!(_mm_srl_epi16),
        ("sse2", "psrl.d") => ints!(_mm_srl_epi32),
        ("sse2", "psrl.q") => ints!(_mm_srl_epi64),
        ("sse2", "psra.w") => ints!(_mm_sra_epi16),
        ("sse2", "psra.d") => ints!(_mm_sra_epi32),
        _ => return None,
    })
}
