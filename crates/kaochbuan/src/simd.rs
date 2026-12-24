//! Intrinsèques SIMD, élément par élément.
use std::rc::Rc;

use hir_ty::next_solver::{Ty, TyKind};
use rustc_abi::{BackendRepr, Primitive};
use rustc_type_ir::inherent::IntoKind;

use crate::{Res, bail, code::{Kind, Num, trunc}, il::Bin, interp::{arith, convert, load, sext, wr}, intrinsics::NativeFn, ty::Cx};

fn lanes<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<(Num, usize)> {
    let l = cx.layout(t)?;
    let dl = cx.db.target_data_layout_or_default(cx.env.krate);
    let BackendRepr::SimdVector { element, count } = &l.backend_repr else {
        // Masques et tables d'indices : tableaux ordinaires.
        if let TyKind::Array(e, n) = t.kind() { return Ok((crate::code::num(cx, e)?, cx.len(n)? as usize)); }
        bail!("vecteur attendu : {t:?}")
    };
    let kind = match element.primitive() { Primitive::Float(_) => Kind::F, Primitive::Int(_, true) => Kind::I, _ => Kind::U };
    Ok((Num { kind, size: element.size(dl).bytes() as u8 }, *count as usize))
}

pub fn native<'db>(cx: &Cx<'db>, name: &str, tys: &[Ty<'db>], ret: Ty<'db>) -> Res<Option<NativeFn>> {
    let Some(op) = name.strip_prefix("simd_") else { return Ok(None) };
    let at = |p: *mut u8, i: usize, n: Num| unsafe { p.add(i * n.size as usize) };
    let zip = |f: Box<dyn Fn(u128, u128) -> u128>| -> Res<NativeFn> {
        let ((t, n), (r, _)) = (lanes(cx, tys[0])?, lanes(cx, ret)?);
        Ok(Rc::new(move |a, d| unsafe { for i in 0..n { wr(at(d, i, r), f(load(at(a[0], i, t), t.size), load(at(a[1], i, t), t.size)), r.size); } Ok(()) }))
    };
    let two = |b: Bin| -> Res<NativeFn> {
        let t = lanes(cx, tys[0])?.0;
        zip(Box::new(move |x, y| { let v = arith(b, t, x, y, t).0; if b.is_cmp() { if v != 0 { u128::MAX } else { 0 } } else { v } }))
    };
    let map = |f: Box<dyn Fn(u128) -> u128>| -> Res<NativeFn> {
        let ((t, n), (r, _)) = (lanes(cx, tys[0])?, lanes(cx, ret)?);
        Ok(Rc::new(move |a, d| unsafe { for i in 0..n { wr(at(d, i, r), f(load(at(a[0], i, t), t.size)), r.size); } Ok(()) }))
    };
    let reduce = |f: Box<dyn Fn(u128, u128) -> u128>, start: Option<u128>| -> Res<NativeFn> {
        let (t, n) = lanes(cx, tys[0])?;
        let r = cx.size(ret)? as u8;
        Ok(Rc::new(move |a, d| unsafe {
            let mut v = start.unwrap_or_else(|| load(a[0], t.size));
            for i in start.is_none() as usize..n { v = f(v, load(at(a[0], i, t), t.size)); }
            wr(d, v, r); Ok(())
        }))
    };
    let float = |f: fn(f64) -> f64| -> Res<NativeFn> {
        let t = lanes(cx, tys[0])?.0;
        map(Box::new(move |x| if t.size == 4 { (f(f32::from_bits(x as u32) as f64) as f32).to_bits() as u128 } else { f(f64::from_bits(x as u64)).to_bits() as u128 }))
    };
    let pick = |b: Bin| -> Res<Box<dyn Fn(u128, u128) -> u128>> { let t = lanes(cx, tys[0])?.0; Ok(Box::new(move |x, y| if arith(b, t, x, y, t).0 != 0 { x } else { y })) };
    Ok(Some(match op {
        "splat" => { let (t, n) = lanes(cx, ret)?; Rc::new(move |a, d| unsafe { for i in 0..n { std::ptr::copy(a[0], at(d, i, t), t.size as usize); } Ok(()) }) }
        "add" => two(Bin::Add)?, "sub" => two(Bin::Sub)?, "mul" => two(Bin::Mul)?, "div" => two(Bin::Div)?, "rem" => two(Bin::Rem)?,
        "shl" => two(Bin::Shl)?, "shr" => two(Bin::Shr)?, "and" => two(Bin::And)?, "or" => two(Bin::Or)?, "xor" => two(Bin::Xor)?,
        "eq" => two(Bin::Eq)?, "ne" => two(Bin::Ne)?, "lt" => two(Bin::Lt)?, "le" => two(Bin::Le)?, "gt" => two(Bin::Gt)?, "ge" => two(Bin::Ge)?,
        "saturating_add" | "saturating_sub" => {
            let (t, b) = (lanes(cx, tys[0])?.0, if op.ends_with("add") { Bin::Add } else { Bin::Sub });
            let top = 1u128 << (t.size as u32 * 8 - 1);
            zip(Box::new(move |x, y| match (arith(b, t, x, y, t), t.kind) {
                ((v, false), _) => v,
                (_, Kind::I) => if sext(x, t.size) < 0 { top } else { top - 1 },
                _ => if b == Bin::Add { u128::MAX } else { 0 },
            }))?
        }
        "neg" => { let t = lanes(cx, tys[0])?.0; map(Box::new(move |x| if t.kind == Kind::F { x ^ 1 << (t.size as u32 * 8 - 1) } else { x.wrapping_neg() }))? }
        "cast" | "as" | "cast_ptr" => { let (f, t) = (lanes(cx, tys[0])?.0, lanes(cx, ret)?.0); map(Box::new(move |x| convert(f, t, x)))? }
        "fabs" => float(f64::abs)?, "fsqrt" => float(f64::sqrt)?, "ceil" => float(f64::ceil)?, "floor" => float(f64::floor)?, "trunc" => float(f64::trunc)?, "round" => float(f64::round)?,
        "bitmask" => {
            let ((t, n), r) = (lanes(cx, tys[0])?, cx.size(ret)?);
            Rc::new(move |a, d| unsafe {
                std::ptr::write_bytes(d, 0, r);
                for i in 0..n { if load(at(a[0], i, t), t.size) >> (t.size as u32 * 8 - 1) & 1 != 0 { *d.add(i / 8) |= 1 << (i % 8); } }
                Ok(())
            })
        }
        "select" => {
            let ((m, n), (t, _)) = (lanes(cx, tys[0])?, lanes(cx, ret)?);
            Rc::new(move |a, d| unsafe { for i in 0..n { let s = if load(at(a[0], i, m), m.size) != 0 { a[1] } else { a[2] }; std::ptr::copy(at(s, i, t), at(d, i, t), t.size as usize); } Ok(()) })
        }
        "select_bitmask" => {
            let (t, n) = lanes(cx, ret)?;
            Rc::new(move |a, d| unsafe { for i in 0..n { let s = if *a[0].add(i / 8) >> (i % 8) & 1 != 0 { a[1] } else { a[2] }; std::ptr::copy(at(s, i, t), at(d, i, t), t.size as usize); } Ok(()) })
        }
        "shuffle" => {
            let ((t, n), (ix, m)) = (lanes(cx, tys[0])?, lanes(cx, tys[2])?);
            Rc::new(move |a, d| unsafe { for i in 0..m { let k = load(at(a[2], i, ix), ix.size) as usize; std::ptr::copy(if k < n { at(a[0], k, t) } else { at(a[1], k - n, t) }, at(d, i, t), t.size as usize); } Ok(()) })
        }
        "insert" | "insert_dyn" => { let ((t, _), n) = (lanes(cx, tys[0])?, cx.size(ret)?); Rc::new(move |a, d| unsafe { std::ptr::copy(a[0], d, n); std::ptr::copy(a[2], at(d, *(a[1] as *const u32) as usize, t), t.size as usize); Ok(()) }) }
        "extract" | "extract_dyn" => { let (t, _) = lanes(cx, tys[0])?; Rc::new(move |a, d| unsafe { std::ptr::copy(at(a[0], *(a[1] as *const u32) as usize, t), d, t.size as usize); Ok(()) }) }
        "reduce_and" => reduce(Box::new(|x, y| x & y), None)?, "reduce_or" => reduce(Box::new(|x, y| x | y), None)?, "reduce_xor" => reduce(Box::new(|x, y| x ^ y), None)?,
        "reduce_max" => reduce(pick(Bin::Gt)?, None)?, "reduce_min" => reduce(pick(Bin::Lt)?, None)?,
        "reduce_all" | "reduce_any" => {
            let ((t, n), all) = (lanes(cx, tys[0])?, op == "reduce_all");
            Rc::new(move |a, d| unsafe { let mut l = (0..n).map(|i| load(at(a[0], i, t), t.size) != 0); *d = if all { l.all(|b| b) } else { l.any(|b| b) } as u8; Ok(()) })
        }
        "reduce_add_ordered" | "reduce_add_unordered" | "reduce_mul_ordered" | "reduce_mul_unordered" => {
            let ((t, n), b, ordered) = (lanes(cx, tys[0])?, if op.contains("add") { Bin::Add } else { Bin::Mul }, op.ends_with("_ordered"));
            Rc::new(move |a, d| unsafe {
                let mut v = if ordered { load(a[1], t.size) } else { load(a[0], t.size) };
                for i in !ordered as usize..n { v = trunc(arith(b, t, v, load(at(a[0], i, t), t.size), t).0, t.size); }
                wr(d, v, t.size); Ok(())
            })
        }
        _ => return Ok(None),
    }))
}
