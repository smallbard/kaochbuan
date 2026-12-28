//! Atomic operations, also for the native code that shares the memory.
use std::rc::Rc;

use hir_ty::next_solver::Ty;

use super::{Call, nop};
use crate::{
    Res,
    codegen::{
        bytecode::NativeFn,
        generate::field_off,
        values::{load, sext, wr},
    },
    il::ty::Cx,
};

/// Size of an atomic value: `core` offers nothing larger than 8 bytes on this processor, except through `core::intrinsics`.
pub fn atomic_size<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<u8> {
    match cx.size(t)? {
        n @ (1 | 2 | 4 | 8) => Ok(n as u8),
        n => Err(format!("atomic operation on {n} bytes")),
    }
}
/// Atomic exchange if the value is still `old`.
unsafe fn swap(p: *mut u8, old: u128, new: u128, n: u8) -> Result<u128, u128> {
    use std::sync::atomic::{Ordering::SeqCst, *};
    macro_rules! go {
        ($a:ty, $t:ty) => {
            unsafe {
                (*(p as *const $a))
                    .compare_exchange(old as $t, new as $t, SeqCst, SeqCst)
                    .map(|v| v as u128)
                    .map_err(|v| v as u128)
            }
        };
    }
    match n {
        1 => go!(AtomicU8, u8),
        2 => go!(AtomicU16, u16),
        4 => go!(AtomicU32, u32),
        8 => go!(AtomicU64, u64),
        _ => unreachable!("checked by `atomic_size`"),
    }
}

pub fn native<'db>(c: &Call<'_, 'db>) -> Res<Option<NativeFn>> {
    let &Call { cx, name, tys, ret, .. } = c;
    // Read, modify, write: atomic also for the native code that shares the memory.
    let rmw = |f: fn(u128, u128, u8) -> u128| -> Res<NativeFn> {
        let n = atomic_size(cx, tys[1])?;
        Ok(Rc::new(move |a, d| unsafe {
            let (p, b) = ((a[0] as *const *mut u8).read_unaligned(), load(a[1], n));
            loop {
                let old = load(p, n);
                if swap(p, old, f(old, b, n), n).is_ok() {
                    wr(d, old, n);
                    return Ok(());
                }
            }
        }))
    };
    Ok(Some(match name {
        // A native call already stops the compiler: only the processor remains to be ordered.
        "atomic_singlethreadfence" => nop(),
        "atomic_fence" => Rc::new(|_, _| {
            std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
            Ok(())
        }),
        "atomic_xchg" => rmw(|_, b, _| b)?,
        "atomic_xadd" => rmw(|a, b, _| a.wrapping_add(b))?,
        "atomic_xsub" => rmw(|a, b, _| a.wrapping_sub(b))?,
        "atomic_and" => rmw(|a, b, _| a & b)?,
        "atomic_nand" => rmw(|a, b, _| !(a & b))?,
        "atomic_or" => rmw(|a, b, _| a | b)?,
        "atomic_xor" => rmw(|a, b, _| a ^ b)?,
        "atomic_umax" => rmw(|a, b, _| a.max(b))?,
        "atomic_umin" => rmw(|a, b, _| a.min(b))?,
        "atomic_max" => rmw(|a, b, n| sext(a, n).max(sext(b, n)) as u128)?,
        "atomic_min" => rmw(|a, b, n| sext(a, n).min(sext(b, n)) as u128)?,
        "atomic_cxchg" | "atomic_cxchgweak" => {
            let n = atomic_size(cx, tys[1])?;
            let (o0, o1) = (field_off(cx, ret, None, 0)?, field_off(cx, ret, None, 1)?);
            Rc::new(move |a, d| unsafe {
                let r = swap(ptr!(a[0]), load(a[1], n), load(a[2], n), n);
                *d.add(o1) = r.is_ok() as u8;
                wr(d.add(o0), r.unwrap_or_else(|v| v), n);
                Ok(())
            })
        }
        _ => return Ok(None),
    }))
}
