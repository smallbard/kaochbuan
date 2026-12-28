//! Reading, writing and comparing memory; pointers.
use std::rc::Rc;

use hir_ty::next_solver::TyKind;
use rustc_type_ir::inherent::IntoKind;

use super::{Call, us_w};
use crate::{Res, codegen::bytecode::NativeFn};

pub fn native<'db>(c: &Call<'_, 'db>) -> Res<Option<NativeFn>> {
    let &Call { cx, name, tys, ret, .. } = c;
    Ok(Some(match name {
        "read_via_copy" | "volatile_load" | "unaligned_volatile_load" => {
            let n = cx.size(ret)?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(ptr!(a[0]), d, n);
                Ok(())
            })
        }
        "write_via_move" | "volatile_store" | "unaligned_volatile_store" => {
            let n = c.size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::copy(a[1], ptr!(a[0]), n);
                Ok(())
            })
        }
        "write_box_via_move" => {
            let n = c.size()?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(a[1], ptr!(a[0]), n);
                us_w(d, us!(a[0]));
                Ok(())
            })
        }
        "select_unpredictable" => {
            let n = c.size()?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(if *a[0] != 0 { a[1] } else { a[2] }, d, n);
                Ok(())
            })
        }
        "copy" | "copy_nonoverlapping" | "volatile_copy_memory" => {
            let n = c.size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::copy(ptr!(a[0]), ptr!(a[1]), us!(a[2]) * n);
                Ok(())
            })
        }
        "write_bytes" => {
            let n = c.size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::write_bytes(ptr!(a[0]), *a[1], us!(a[2]) * n);
                Ok(())
            })
        }
        "typed_swap_nonoverlapping" => {
            let n = c.size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::swap_nonoverlapping(ptr!(a[0]), ptr!(a[1]), n);
                Ok(())
            })
        }
        "compare_bytes" => Rc::new(|a, d| unsafe {
            let n = us!(a[2]);
            let (x, y) = (std::slice::from_raw_parts(ptr!(a[0]), n), std::slice::from_raw_parts(ptr!(a[1]), n));
            (d as *mut i32).write_unaligned(x.cmp(y) as i32);
            Ok(())
        }),
        "raw_eq" => {
            let n = c.size()?;
            Rc::new(move |a, d| unsafe {
                *d = (std::slice::from_raw_parts(ptr!(a[0]), n) == std::slice::from_raw_parts(ptr!(a[1]), n)) as u8;
                Ok(())
            })
        }
        "offset" | "arith_offset" => {
            let p = match tys[0].kind() {
                TyKind::RawPtr(t, _) => t,
                _ => c.ty()?,
            };
            let (n, fat) = (cx.size(p)?, cx.size(ret)? == 16);
            Rc::new(move |a, d| unsafe {
                us_w(d, us!(a[0]).wrapping_add(us!(a[1]).wrapping_mul(n)));
                if fat {
                    us_w(d.add(8), us!(a[0].add(8)));
                }
                Ok(())
            })
        }
        "ptr_offset_from" | "ptr_offset_from_unsigned" => {
            let n = c.size()?.max(1) as isize;
            Rc::new(move |a, d| unsafe {
                us_w(d, ((us!(a[0]) as isize).wrapping_sub(us!(a[1]) as isize) / n) as usize);
                Ok(())
            })
        }
        "ptr_mask" => Rc::new(|a, d| unsafe {
            us_w(d, us!(a[0]) & us!(a[1]));
            Ok(())
        }),
        "ptr_metadata" => {
            let n = cx.size(ret)?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(a[0].add(8), d, n);
                Ok(())
            })
        }
        "aggregate_raw_ptr" => {
            let n = cx.size(ret)?;
            Rc::new(move |a, d| unsafe {
                us_w(d, us!(a[0]));
                if n == 16 {
                    us_w(d.add(8), us!(a[1]));
                }
                Ok(())
            })
        }
        "slice_get_unchecked" => {
            let e = match cx.deref_ty(ret)?.kind() {
                _ if cx.size(ret)? == 8 => cx.size(cx.deref_ty(ret)?)?,
                k => return Err(format!("slice_get_unchecked to {k:?}")),
            };
            Rc::new(move |a, d| unsafe {
                us_w(d, us!(a[0]) + us!(a[1]) * e);
                Ok(())
            })
        }
        _ => return Ok(None),
    }))
}
