//! Sizes, alignments, discriminants and names of the types.
use std::rc::Rc;

use hir_ty::next_solver::TyKind;
use rustc_type_ir::inherent::IntoKind;

use super::{Call, konst, us_w};
use crate::{
    Res,
    codegen::{
        bytecode::{NativeFn, VTable},
        generate::{discriminants, tag_of},
        values::{get_variant, wr},
    },
    front::type_name::type_name,
};

pub fn native<'db>(c: &Call<'_, 'db>) -> Res<Option<NativeFn>> {
    let &Call { m, cx, name, tys, ret, .. } = c;
    Ok(Some(match name {
        "align_of" | "min_align_of" | "pref_align_of" => konst(cx.layout(c.ty()?)?.align.bytes() as u128, 8),
        "needs_drop" => konst(cx.needs_drop(c.ty()?) as u128, 1),
        "size_of_val" | "align_of_val" => {
            let want_size = name == "size_of_val";
            let t = c.ty()?;
            let l = cx.layout(t)?;
            let (s, al) = (l.size.bytes_usize(), l.align.bytes() as usize);
            match cx.tail(t).map(|t| t.kind()) {
                None => konst(if want_size { s } else { al } as u128, 8),
                Some(TyKind::Dynamic(..)) => Rc::new(move |a, d| unsafe {
                    let v = &*(us!(a[0].add(8)) as *const VTable<'_>);
                    let al = al.max(v.align);
                    us_w(d, if want_size { (s.next_multiple_of(v.align) + v.size).next_multiple_of(al) } else { al });
                    Ok(())
                }),
                Some(k) => {
                    let e = match k {
                        TyKind::Slice(e) => cx.size(e)?,
                        _ => 1,
                    };
                    let head = if matches!(t.kind(), TyKind::Slice(_) | TyKind::Str) {
                        0
                    } else {
                        l.fields.offset(l.fields.count() - 1).bytes_usize()
                    };
                    Rc::new(move |a, d| unsafe {
                        us_w(d, if want_size { (head + us!(a[0].add(8)) * e).next_multiple_of(al) } else { al });
                        Ok(())
                    })
                }
            }
        }
        "vtable_size" => Rc::new(|a, d| unsafe {
            us_w(d, (*(us!(a[0]) as *const VTable<'_>)).size);
            Ok(())
        }),
        "vtable_align" => Rc::new(|a, d| unsafe {
            us_w(d, (*(us!(a[0]) as *const VTable<'_>)).align);
            Ok(())
        }),
        "discriminant_value" => {
            let t = c.ty()?;
            let (tag, ds, n) = (tag_of(cx, t, cx.layout(t)?)?, discriminants(cx, t)?, cx.size(ret)? as u8);
            Rc::new(move |a, d| unsafe {
                wr(d, ds[get_variant(ptr!(a[0]), &tag) as usize], n);
                Ok(())
            })
        }
        "variant_count" => konst(discriminants(cx, c.ty()?)?.len() as u128, 8),
        "type_id" => {
            let (id, n) = (m.type_id(c.ty()?), cx.size(ret)?);
            Rc::new(move |_, d| unsafe {
                for i in 0..n / 8 {
                    us_w(d.add(i * 8), id);
                }
                Ok(())
            })
        }
        "type_name" => {
            let s: &'static str = type_name(cx, c.ty()?).leak();
            Rc::new(move |_, d| unsafe {
                us_w(d, s.as_ptr() as usize);
                us_w(d.add(8), s.len());
                Ok(())
            })
        }
        "type_id_eq" => {
            let n = cx.size(tys[0])?;
            Rc::new(move |a, d| unsafe {
                *d = (std::slice::from_raw_parts(a[0], n) == std::slice::from_raw_parts(a[1], n)) as u8;
                Ok(())
            })
        }
        _ => return Ok(None),
    }))
}
