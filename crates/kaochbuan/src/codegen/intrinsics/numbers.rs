//! Integers and floats.
use std::rc::Rc;

use super::Call;
use crate::{
    Res,
    codegen::{
        bytecode::NativeFn,
        generate::num,
        values::{Kind, arith, convert, load, sext, wr},
    },
    il::Bin,
};

pub fn native<'db>(c: &Call<'_, 'db>) -> Res<Option<NativeFn>> {
    let &Call { cx, name, tys, ret, .. } = c;
    let bits = |f: fn(u128, u32) -> u128| -> Res<NativeFn> {
        let (n, r) = (cx.size(tys[0])? as u8, cx.size(ret)? as u8);
        Ok(Rc::new(move |a, d| unsafe {
            wr(d, f(load(a[0], n), n as u32 * 8), r);
            Ok(())
        }))
    };
    let float = |f: fn(f64) -> f64, g: fn(f32) -> f32| -> Res<NativeFn> {
        Ok(if cx.size(tys[0])? == 4 {
            Rc::new(move |a, d| unsafe {
                (d as *mut f32).write_unaligned(g((a[0] as *const f32).read_unaligned()));
                Ok(())
            })
        } else {
            Rc::new(move |a, d| unsafe {
                (d as *mut f64).write_unaligned(f((a[0] as *const f64).read_unaligned()));
                Ok(())
            })
        })
    };
    let float2 = |f: fn(f64, f64) -> f64, g: fn(f32, f32) -> f32| -> Res<NativeFn> {
        Ok(if cx.size(tys[0])? == 4 {
            Rc::new(move |a, d| unsafe {
                (d as *mut f32)
                    .write_unaligned(g((a[0] as *const f32).read_unaligned(), (a[1] as *const f32).read_unaligned()));
                Ok(())
            })
        } else {
            Rc::new(move |a, d| unsafe {
                (d as *mut f64)
                    .write_unaligned(f((a[0] as *const f64).read_unaligned(), (a[1] as *const f64).read_unaligned()));
                Ok(())
            })
        })
    };
    Ok(Some(match name {
        "saturating_add" | "saturating_sub" => {
            let op = if name == "saturating_add" { Bin::Add } else { Bin::Sub };
            let t = num(cx, tys[0])?;
            Rc::new(move |a, d| unsafe {
                let (x, y) = (load(a[0], t.size), load(a[1], t.size));
                let (v, o) = arith(op, t, x, y, t);
                let top = 1u128 << (t.size as u32 * 8 - 1);
                let v = match (o, t.kind) {
                    (false, _) => v,
                    (_, Kind::I) => {
                        if sext(x, t.size) < 0 {
                            top
                        } else {
                            top - 1
                        }
                    }
                    _ => {
                        if op == Bin::Add {
                            u128::MAX
                        } else {
                            0
                        }
                    }
                };
                wr(d, v, t.size);
                Ok(())
            })
        }
        "rotate_left" | "rotate_right" => {
            let n = cx.size(tys[0])? as u8;
            let left = name == "rotate_left";
            Rc::new(move |a, d| unsafe {
                let b = n as u32 * 8;
                let s = (a[1] as *const u32).read_unaligned() % b;
                let s = if left { s } else { (b - s) % b };
                let x = load(a[0], n);
                wr(d, if s == 0 { x } else { x << s | x >> (b - s) }, n);
                Ok(())
            })
        }
        "ctpop" => bits(|x, _| x.count_ones() as u128)?,
        "ctlz" | "ctlz_nonzero" => bits(|x, b| (x.leading_zeros() - (128 - b)) as u128)?,
        "cttz" | "cttz_nonzero" => bits(|x, b| x.trailing_zeros().min(b) as u128)?,
        "bswap" => bits(|x, b| x.swap_bytes() >> (128 - b))?,
        "bitreverse" => bits(|x, b| x.reverse_bits() >> (128 - b))?,
        "three_way_compare" => {
            let t = num(cx, tys[0])?;
            Rc::new(move |a, d| unsafe {
                let (x, y) = (load(a[0], t.size), load(a[1], t.size));
                *d = if arith(Bin::Lt, t, x, y, t).0 != 0 { 255 } else { (x != y) as u8 };
                Ok(())
            })
        }
        "float_to_int_unchecked" => {
            let (f, t) = (num(cx, tys[0])?, num(cx, ret)?);
            Rc::new(move |a, d| unsafe {
                wr(d, convert(f, t, load(a[0], f.size)), t.size);
                Ok(())
            })
        }
        "fabs" | "fabsf64" | "fabsf32" => float(f64::abs, f32::abs)?,
        "sqrtf64" | "sqrtf32" => float(f64::sqrt, f32::sqrt)?,
        "sin" => float(f64::sin, f32::sin)?,
        "cos" => float(f64::cos, f32::cos)?,
        "exp" => float(f64::exp, f32::exp)?,
        "exp2" => float(f64::exp2, f32::exp2)?,
        "log" => float(f64::ln, f32::ln)?,
        "log2" => float(f64::log2, f32::log2)?,
        "log10" => float(f64::log10, f32::log10)?,
        "floorf64" | "floorf32" => float(f64::floor, f32::floor)?,
        "ceilf64" | "ceilf32" => float(f64::ceil, f32::ceil)?,
        "truncf64" | "truncf32" => float(f64::trunc, f32::trunc)?,
        "roundf64" | "roundf32" => float(f64::round, f32::round)?,
        "round_ties_even_f64" | "round_ties_even_f32" => float(f64::round_ties_even, f32::round_ties_even)?,
        "powf64" | "powf32" => float2(f64::powf, f32::powf)?,
        "powif64" => Rc::new(|a, d| unsafe {
            (d as *mut f64)
                .write_unaligned((a[0] as *const f64).read_unaligned().powi((a[1] as *const i32).read_unaligned()));
            Ok(())
        }),
        "powif32" => Rc::new(|a, d| unsafe {
            (d as *mut f32)
                .write_unaligned((a[0] as *const f32).read_unaligned().powi((a[1] as *const i32).read_unaligned()));
            Ok(())
        }),
        "copysignf64" | "copysignf32" => float2(f64::copysign, f32::copysign)?,
        "maximum_number_nsz_f64" | "maximum_number_nsz_f32" | "maxnumf64" | "maxnumf32" => float2(f64::max, f32::max)?,
        "minimum_number_nsz_f64" | "minimum_number_nsz_f32" | "minnumf64" | "minnumf32" => float2(f64::min, f32::min)?,
        "fmaf64" | "fmuladdf64" => Rc::new(|a, d| unsafe {
            (d as *mut f64).write_unaligned(
                (a[0] as *const f64)
                    .read_unaligned()
                    .mul_add((a[1] as *const f64).read_unaligned(), (a[2] as *const f64).read_unaligned()),
            );
            Ok(())
        }),
        _ => return Ok(None),
    }))
}
