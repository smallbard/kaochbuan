//! Intrinsics and functions of the allocator, implemented by the machine.
use std::rc::Rc;

use hir_ty::next_solver::{GenericArgs, Ty, TyKind};
use rustc_type_ir::inherent::IntoKind;

use crate::{
    Res,
    code::{Kind, Lp, Op, Step, Val, discriminants, num, tag_of},
    il::Bin,
    interp::{Machine, VTable, arith, get_variant, load, sext, wr},
};

/// Receives the address of each argument and that of the result.
pub type NativeFn = Rc<dyn Fn(&[*mut u8], *mut u8) -> Res<()>>;

/// What the machine code does itself, without going through the closure. None of this fails.
#[derive(Clone, Copy)]
pub enum Direct {
    Nop,
    /// Address of a function whose arguments each fit in an 8-byte register, and whether it returns a value.
    Call(usize, bool),
    /// Copy of elements of this size, which may overlap.
    Copy(usize),
    /// Choice between two values of this size: 1, 2, 4, 8 or 16.
    Select(usize),
}

/// For the allocator, the size and the alignment are valid: the standard library made sure of it.
pub fn direct<'db>(cx: &crate::ty::Cx<'db>, name: &str, ga: GenericArgs<'db>) -> Res<Option<Direct>> {
    use std::alloc::Layout;
    unsafe extern "C" fn alloc(n: usize, a: usize) -> *mut u8 {
        unsafe { std::alloc::alloc(Layout::from_size_align_unchecked(n, a)) }
    }
    unsafe extern "C" fn zeroed(n: usize, a: usize) -> *mut u8 {
        unsafe { std::alloc::alloc_zeroed(Layout::from_size_align_unchecked(n, a)) }
    }
    unsafe extern "C" fn dealloc(p: *mut u8, n: usize, a: usize) {
        unsafe { std::alloc::dealloc(p, Layout::from_size_align_unchecked(n, a)) }
    }
    unsafe extern "C" fn realloc(p: *mut u8, n: usize, a: usize, new: usize) -> *mut u8 {
        unsafe { std::alloc::realloc(p, Layout::from_size_align_unchecked(n, a), new) }
    }
    let size = || cx.size(ga.as_slice().iter().find_map(|a| a.ty()).ok_or("type expected")?);
    Ok(Some(match name {
        "copy" | "copy_nonoverlapping" => Direct::Copy(size()?),
        "select_unpredictable" => match size()? {
            0 => Direct::Nop,
            n @ (1 | 2 | 4 | 8 | 16) => Direct::Select(n),
            _ => return Ok(None),
        },
        "__rust_alloc" => Direct::Call(alloc as *const () as usize, true),
        "__rust_alloc_zeroed" => Direct::Call(zeroed as *const () as usize, true),
        "__rust_dealloc" => Direct::Call(dealloc as *const () as usize, false),
        "__rust_realloc" => Direct::Call(realloc as *const () as usize, true),
        "__rust_no_alloc_shim_is_unstable_v2" => Direct::Nop,
        _ => return Ok(None),
    }))
}

/// Functions of `extern` blocks that the machine runs itself: the runtime of the standard library (`__rust_alloc`…), the
/// functions of the libc that must know the machine, and those of Miri, whose `cfg` the standard library is read with.
pub fn intercepted(symbol: &str) -> bool {
    symbol.starts_with("__rust_")
        || symbol.starts_with("miri_")
        || matches!(
            symbol,
            "abort"
                | "exit"
                | "signal"
                | "sigaction"
                | "pthread_create"
                | "pthread_key_create"
                | "pthread_key_delete"
                | "pthread_attr_setstacksize"
        )
}

/// `syscall0` to `syscall6` of `rustix`, with their variants.
pub fn raw_syscall(name: &str) -> bool {
    name.strip_prefix("syscall")
        .is_some_and(|n| matches!(n.strip_suffix("_readonly").unwrap_or(n), "0" | "1" | "2" | "3" | "4" | "5" | "6"))
}

/// `None`: no implementation here, the fallback body of the library is used.
pub fn native<'db>(
    m: &Machine<'db>,
    name: &str,
    ga: GenericArgs<'db>,
    tys: &[Ty<'db>],
    ret: Ty<'db>,
) -> Res<Option<NativeFn>> {
    let cx = &m.cx;
    let t0 = ga.as_slice().iter().find_map(|a| a.ty());
    let ty = || t0.ok_or_else(|| format!("{name}: type expected"));
    let size = || cx.size(ty()?);
    fn konst(v: u128, n: usize) -> NativeFn {
        Rc::new(move |_, d| {
            unsafe { wr(d, v, n as u8) };
            Ok(())
        })
    }
    fn nop() -> NativeFn {
        Rc::new(|_, _| Ok(()))
    }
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
                *(d as *mut f32) = g(*(a[0] as *const f32));
                Ok(())
            })
        } else {
            Rc::new(move |a, d| unsafe {
                *(d as *mut f64) = f(*(a[0] as *const f64));
                Ok(())
            })
        })
    };
    let float2 = |f: fn(f64, f64) -> f64, g: fn(f32, f32) -> f32| -> Res<NativeFn> {
        Ok(if cx.size(tys[0])? == 4 {
            Rc::new(move |a, d| unsafe {
                *(d as *mut f32) = g(*(a[0] as *const f32), *(a[1] as *const f32));
                Ok(())
            })
        } else {
            Rc::new(move |a, d| unsafe {
                *(d as *mut f64) = f(*(a[0] as *const f64), *(a[1] as *const f64));
                Ok(())
            })
        })
    };
    // Read, modify, write: atomic also for the native code that shares the memory.
    let rmw = |f: fn(u128, u128, u8) -> u128| -> Res<NativeFn> {
        let n = atomic_size(cx, tys[1])?;
        Ok(Rc::new(move |a, d| unsafe {
            let (p, b) = (*(a[0] as *const *mut u8), load(a[1], n));
            loop {
                let old = load(p, n);
                if swap(p, old, f(old, b, n), n).is_ok() {
                    wr(d, old, n);
                    return Ok(());
                }
            }
        }))
    };
    macro_rules! ptr {
        ($a:expr) => {
            *($a as *const *mut u8)
        };
    }
    macro_rules! us {
        ($a:expr) => {
            *($a as *const usize)
        };
    }
    Ok(Some(match name {
        "align_of" | "min_align_of" | "pref_align_of" => konst(cx.layout(ty()?)?.align.bytes() as u128, 8),
        "needs_drop" => konst(cx.needs_drop(ty()?) as u128, 1),
        "size_of_val" | "align_of_val" => {
            let want_size = name == "size_of_val";
            let t = ty()?;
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
        "read_via_copy" | "volatile_load" | "unaligned_volatile_load" => {
            let n = cx.size(ret)?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(ptr!(a[0]), d, n);
                Ok(())
            })
        }
        "write_via_move" | "volatile_store" | "unaligned_volatile_store" => {
            let n = size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::copy(a[1], ptr!(a[0]), n);
                Ok(())
            })
        }
        "write_box_via_move" => {
            let n = size()?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(a[1], ptr!(a[0]), n);
                us_w(d, us!(a[0]));
                Ok(())
            })
        }
        // Returns the payload put in a box by the unwinding.
        "__rust_panic_cleanup" => Rc::new(|a, d| unsafe {
            *(d as *mut [usize; 2]) = *Box::from_raw(ptr!(a[0]) as *mut [usize; 2]);
            Ok(())
        }),
        "__rust_no_alloc_shim_is_unstable_v2" | "const_deallocate" => nop(),
        // A native call already stops the compiler: only the processor remains to be ordered.
        "atomic_singlethreadfence" => nop(),
        "atomic_fence" => Rc::new(|_, _| {
            std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
            Ok(())
        }),
        "abort" | "unreachable" => {
            let n = name.to_owned();
            Rc::new(move |_, _| Err(format!("{n}() executed")))
        }
        "select_unpredictable" => {
            let n = size()?;
            Rc::new(move |a, d| unsafe {
                std::ptr::copy(if *a[0] != 0 { a[1] } else { a[2] }, d, n);
                Ok(())
            })
        }
        "copy" | "copy_nonoverlapping" | "volatile_copy_memory" => {
            let n = size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::copy(ptr!(a[0]), ptr!(a[1]), us!(a[2]) * n);
                Ok(())
            })
        }
        "write_bytes" => {
            let n = size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::write_bytes(ptr!(a[0]), *a[1], us!(a[2]) * n);
                Ok(())
            })
        }
        "typed_swap_nonoverlapping" => {
            let n = size()?;
            Rc::new(move |a, _| unsafe {
                std::ptr::swap_nonoverlapping(ptr!(a[0]), ptr!(a[1]), n);
                Ok(())
            })
        }
        "compare_bytes" => Rc::new(|a, d| unsafe {
            let n = us!(a[2]);
            let (x, y) = (std::slice::from_raw_parts(ptr!(a[0]), n), std::slice::from_raw_parts(ptr!(a[1]), n));
            *(d as *mut i32) = x.cmp(y) as i32;
            Ok(())
        }),
        "raw_eq" => {
            let n = size()?;
            Rc::new(move |a, d| unsafe {
                *d = (std::slice::from_raw_parts(ptr!(a[0]), n) == std::slice::from_raw_parts(ptr!(a[1]), n)) as u8;
                Ok(())
            })
        }
        "offset" | "arith_offset" => {
            let p = match tys[0].kind() {
                TyKind::RawPtr(t, _) => t,
                _ => ty()?,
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
            let n = size()?.max(1) as isize;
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
        "vtable_size" => Rc::new(|a, d| unsafe {
            us_w(d, (*(us!(a[0]) as *const VTable<'_>)).size);
            Ok(())
        }),
        "vtable_align" => Rc::new(|a, d| unsafe {
            us_w(d, (*(us!(a[0]) as *const VTable<'_>)).align);
            Ok(())
        }),
        "discriminant_value" => {
            let t = ty()?;
            let (tag, ds, n) = (tag_of(cx, t, cx.layout(t)?)?, discriminants(cx, t)?, cx.size(ret)? as u8);
            Rc::new(move |a, d| unsafe {
                wr(d, ds[get_variant(ptr!(a[0]), &tag) as usize], n);
                Ok(())
            })
        }
        "variant_count" => konst(discriminants(cx, ty()?)?.len() as u128, 8),
        "type_id" => {
            let (id, n) = (m.type_id(ty()?), cx.size(ret)?);
            Rc::new(move |_, d| unsafe {
                for i in 0..n / 8 {
                    us_w(d.add(i * 8), id);
                }
                Ok(())
            })
        }
        "type_name" => {
            let s: &'static str = crate::type_name::type_name(cx, ty()?).leak();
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
                let s = *(a[1] as *const u32) % b;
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
                wr(d, crate::interp::convert(f, t, load(a[0], f.size)), t.size);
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
            *(d as *mut f64) = (*(a[0] as *const f64)).powi(*(a[1] as *const i32));
            Ok(())
        }),
        "powif32" => Rc::new(|a, d| unsafe {
            *(d as *mut f32) = (*(a[0] as *const f32)).powi(*(a[1] as *const i32));
            Ok(())
        }),
        "copysignf64" | "copysignf32" => float2(f64::copysign, f32::copysign)?,
        "maximum_number_nsz_f64" | "maximum_number_nsz_f32" | "maxnumf64" | "maxnumf32" => float2(f64::max, f32::max)?,
        "minimum_number_nsz_f64" | "minimum_number_nsz_f32" | "minnumf64" | "minnumf32" => float2(f64::min, f32::min)?,
        "fmaf64" | "fmuladdf64" => Rc::new(|a, d| unsafe {
            *(d as *mut f64) = (*(a[0] as *const f64)).mul_add(*(a[1] as *const f64), *(a[2] as *const f64));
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
            let (o0, o1) = (crate::code::field_off(cx, ret, None, 0)?, crate::code::field_off(cx, ret, None, 1)?);
            Rc::new(move |a, d| unsafe {
                let r = swap(ptr!(a[0]), load(a[1], n), load(a[2], n), n);
                *d.add(o1) = r.is_ok() as u8;
                wr(d.add(o0), r.unwrap_or_else(|v| v), n);
                Ok(())
            })
        }

        "__rust_alloc" | "__rust_alloc_zeroed" => {
            let zero = name.ends_with("zeroed");
            Rc::new(move |a, d| unsafe {
                let l = std::alloc::Layout::from_size_align(us!(a[0]), us!(a[1])).map_err(|e| e.to_string())?;
                us_w(d, if zero { std::alloc::alloc_zeroed(l) } else { std::alloc::alloc(l) } as usize);
                Ok(())
            })
        }
        "__rust_dealloc" => Rc::new(|a, _| unsafe {
            std::alloc::dealloc(
                ptr!(a[0]),
                std::alloc::Layout::from_size_align(us!(a[1]), us!(a[2])).map_err(|e| e.to_string())?,
            );
            Ok(())
        }),
        "__rust_realloc" => Rc::new(|a, d| unsafe {
            us_w(
                d,
                std::alloc::realloc(
                    ptr!(a[0]),
                    std::alloc::Layout::from_size_align(us!(a[1]), us!(a[2])).map_err(|e| e.to_string())?,
                    us!(a[3]),
                ) as usize,
            );
            Ok(())
        }),
        // No processor extension announced: the crates keep their base version (SSE2).
        "__cpuid" | "__cpuid_count" | "_xgetbv" => {
            let n = cx.size(ret)?;
            Rc::new(move |_, d| unsafe {
                std::ptr::write_bytes(d, 0, n);
                Ok(())
            })
        }
        // The interpreter needs more stack than the program asks for.
        "pthread_create" => {
            let h = crate::interp::Handle::new(m);
            Rc::new(move |a, d| unsafe {
                *(d as *mut i32) = crate::sync::create(h, a);
                Ok(())
            })
        }
        "pthread_key_create" => {
            let h = crate::interp::Handle::new(m);
            Rc::new(move |a, d| unsafe {
                let r = libc::pthread_key_create(*(a[0] as *const _), None);
                if r == 0 && us!(a[1]) != 0 {
                    h.get().keys.lock().unwrap().push((**(a[0] as *const *const libc::pthread_key_t), us!(a[1])));
                }
                *(d as *mut i32) = r;
                Ok(())
            })
        }
        "pthread_key_delete" => {
            let h = crate::interp::Handle::new(m);
            Rc::new(move |a, d| unsafe {
                let k = *(a[0] as *const libc::pthread_key_t);
                h.get().keys.lock().unwrap().retain(|x| x.0 != k);
                *(d as *mut i32) = libc::pthread_key_delete(k);
                Ok(())
            })
        }
        "exit" => {
            let h = crate::interp::Handle::new(m);
            Rc::new(move |a, _| {
                let m = h.get();
                if m.live && *m.main_thread.lock().unwrap() == Some(std::thread::current().id()) {
                    m.thread().exiting.set(Some(unsafe { *(a[0] as *const i32) }));
                    return Err("exit".into());
                }
                m.outside(|| {
                    h.get().finish_thread();
                    unsafe { libc::exit(*(a[0] as *const i32)) }
                });
                Ok(())
            })
        }
        "miri_spin_loop" => Rc::new(|_, _| {
            std::hint::spin_loop();
            Ok(())
        }),
        "min_stack_size" => konst(libc::PTHREAD_STACK_MIN as u128, 8),
        "pthread_attr_setstacksize" => Rc::new(|a, d| unsafe {
            *(d as *mut i32) = libc::pthread_attr_setstacksize(ptr!(a[0]) as *mut _, us!(a[1]).max(256 << 20));
            Ok(())
        }),
        n if raw_syscall(n) => {
            let (h, count) = (crate::interp::Handle::new(m), tys.len());
            Rc::new(move |a, d| unsafe {
                let mut x = [0usize; 7];
                for (x, a) in x.iter_mut().zip(&a[..count]) {
                    *x = us!(*a);
                }
                let mut r = x[0];
                h.get().outside(|| std::arch::asm!("syscall", inlateout("rax") r, in("rdi") x[1], in("rsi") x[2], in("rdx") x[3], in("r10") x[4], in("r8") x[5], in("r9") x[6], lateout("rcx") _, lateout("r11") _, options(nostack)));
                us_w(d, r);
                Ok(())
            })
        }
        "sigaction" => Rc::new(|a, d| unsafe {
            *(d as *mut i32) =
                crate::signal::action(*(a[0] as *const i32), ptr!(a[1]) as *const _, ptr!(a[2]) as *mut _);
            Ok(())
        }),
        "signal" => Rc::new(|a, d| unsafe {
            us_w(d, crate::signal::simple(*(a[0] as *const i32), us!(a[1])));
            Ok(())
        }),
        _ => return crate::simd::native(cx, name, tys, ret),
    }))
}

/// Size of an atomic value: `core` offers nothing larger than 8 bytes on this processor, except through `core::intrinsics`.
fn atomic_size<'db>(cx: &crate::ty::Cx<'db>, t: Ty<'db>) -> Res<u8> {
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
/// Aligned addresses, sizes 1, 2, 4 or 8: the only ones `core` offers on this processor.
pub unsafe fn atomic_load(p: *const u8, d: *mut u8, n: u8) {
    use std::sync::atomic::{Ordering::SeqCst, *};
    macro_rules! go {
        ($a:ty, $t:ty) => {
            unsafe { (d as *mut $t).write_unaligned((*(p as *const $a)).load(SeqCst)) }
        };
    }
    match n {
        1 => go!(AtomicU8, u8),
        2 => go!(AtomicU16, u16),
        4 => go!(AtomicU32, u32),
        _ => go!(AtomicU64, u64),
    }
}
pub unsafe fn atomic_store(p: *mut u8, s: *const u8, n: u8) {
    use std::sync::atomic::{Ordering::SeqCst, *};
    macro_rules! go {
        ($a:ty, $t:ty) => {
            unsafe { (*(p as *const $a)).store((s as *const $t).read_unaligned(), SeqCst) }
        };
    }
    match n {
        1 => go!(AtomicU8, u8),
        2 => go!(AtomicU16, u16),
        4 => go!(AtomicU32, u32),
        _ => go!(AtomicU64, u64),
    }
}
unsafe fn us_w(d: *mut u8, v: usize) {
    unsafe { (d as *mut usize).write_unaligned(v) }
}

/// Intrinsics that are simple instructions: the optimizer can then understand them. Asked before `native`.
pub fn simple<'db>(
    m: &Machine<'db>,
    name: &str,
    ga: GenericArgs<'db>,
    args: &[Val],
    tys: &[Ty<'db>],
    d: &Lp,
    ret: Ty<'db>,
) -> Res<Option<Vec<Op<'db>>>> {
    let cx = &m.cx;
    let deref = |v: &Val| match v {
        Val::P(p) => {
            let mut s = p.steps.to_vec();
            s.push(Step::Deref);
            Some(Lp { base: p.base, steps: s.into() })
        }
        _ => None,
    };
    let slot = |v: &Val| match v {
        Val::P(p) if p.steps.is_empty() => Some(p.base),
        _ => None,
    };
    let bin = |op: Bin| -> Res<Option<Vec<Op<'db>>>> {
        Ok(Some(vec![Op::Bin {
            op,
            t: num(cx, tys[0])?,
            u: num(cx, tys[1])?,
            d: d.clone(),
            a: args[0].clone(),
            b: args[1].clone(),
        }]))
    };
    let konst = |c: u128, n: usize| Ok(Some(vec![Op::Copy { d: d.clone(), s: Val::c(c), n }]));
    let size = || cx.size(ga.as_slice().iter().find_map(|a| a.ty()).ok_or("type expected")?);
    match name {
        // The two halves of a wide pointer: `len`, `from_raw_parts`, slicing.
        "ptr_metadata" => Ok(match cx.size(ret)? {
            0 => Some(vec![]),
            8 => Some(vec![Op::Copy {
                d: d.clone(),
                s: match &args[0] {
                    Val::C(c) => Val::c(c.get() >> 64),
                    Val::M(p) => Val::M(p.wrapping_add(8)),
                    Val::P(p) => Val::P(crate::opt::at(p, 8)),
                },
                n: 8,
            }]),
            _ => None,
        }),
        "aggregate_raw_ptr" => {
            let first = Op::Copy { d: d.clone(), s: args[0].clone(), n: 8 };
            if cx.size(ret)? == 8 {
                return Ok(Some(vec![first]));
            }
            // The first copy must not overwrite the metadata.
            let apart = match &args[1] {
                Val::P(p) => d.steps.is_empty() && p.steps.is_empty() && (p.base + 8 <= d.base || p.base >= d.base + 8),
                _ => true,
            };
            Ok(apart.then(|| vec![first, Op::Copy { d: crate::opt::at(d, 8), s: args[1].clone(), n: 8 }]))
        }
        "wrapping_add" | "unchecked_add" | "fadd_algebraic" | "fadd_fast" => bin(Bin::Add),
        "wrapping_sub" | "unchecked_sub" | "fsub_algebraic" | "fsub_fast" => bin(Bin::Sub),
        "wrapping_mul" | "unchecked_mul" | "fmul_algebraic" | "fmul_fast" => bin(Bin::Mul),
        "unchecked_div" | "exact_div" | "fdiv_algebraic" | "fdiv_fast" => bin(Bin::Div),
        "unchecked_rem" => bin(Bin::Rem),
        "unchecked_shl" => bin(Bin::Shl),
        "unchecked_shr" => bin(Bin::Shr),
        "disjoint_bitor" => bin(Bin::Or),
        "add_with_overflow" | "sub_with_overflow" | "mul_with_overflow" => {
            let op = match name {
                "add_with_overflow" => Bin::Add,
                "sub_with_overflow" => Bin::Sub,
                _ => Bin::Mul,
            };
            let t = num(cx, tys[0])?;
            let (o0, o1) = (crate::code::field_off(cx, ret, None, 0)?, crate::code::field_off(cx, ret, None, 1)?);
            Ok(Some(vec![Op::Checked {
                op,
                t,
                u: t,
                d: crate::opt::at(d, o0),
                f: crate::opt::at(d, o1),
                a: args[0].clone(),
                b: args[1].clone(),
            }]))
        }
        "ub_checks" | "contract_checks" | "is_val_statically_known" => konst(0, 1),
        "overflow_checks" => konst(1, 1),
        "size_of" => konst(size()? as u128, 8),
        "forget"
        | "assume"
        | "miri_promise_symbolic_alignment"
        | "cold_path"
        | "assert_inhabited"
        | "assert_zero_valid"
        | "assert_mem_uninitialized_valid" => Ok(Some(vec![])),
        "likely" | "unlikely" => Ok(Some(vec![Op::Copy { d: d.clone(), s: args[0].clone(), n: 1 }])),
        // The last two are the methods of `FnPtr`.
        "transmute" | "transmute_unchecked" | "black_box" | "as_ptr" | "from_ptr" => {
            Ok(Some(vec![Op::Copy { d: d.clone(), s: args[0].clone(), n: cx.size(ret)? }]))
        }
        "atomic_load" => Ok(Some(vec![Op::Load { d: d.clone(), p: args[0].clone(), n: atomic_size(cx, ret)? }])),
        "atomic_store" => {
            Ok(Some(vec![Op::Store { p: args[0].clone(), s: args[1].clone(), n: atomic_size(cx, tys[1])? }]))
        }
        // A volatile read of the size of a word must not be split: another thread may be writing.
        "volatile_load" if matches!(cx.size(ret)?, 1 | 2 | 4 | 8) => {
            Ok(Some(vec![Op::Load { d: d.clone(), p: args[0].clone(), n: cx.size(ret)? as u8 }]))
        }
        "read_via_copy" | "volatile_load" | "unaligned_volatile_load" => {
            let n = cx.size(ret)?;
            Ok(deref(&args[0]).map(|p| vec![Op::Copy { d: d.clone(), s: Val::P(p), n }]))
        }
        "write_via_move" | "volatile_store" | "unaligned_volatile_store" => {
            let n = cx.size(tys[1])?;
            Ok(deref(&args[0]).map(|p| vec![Op::Copy { d: p, s: args[1].clone(), n }]))
        }
        "offset" | "arith_offset" | "slice_get_unchecked"
            if cx.size(tys[0])? == 8 || name == "slice_get_unchecked" && cx.size(ret)? == 8 =>
        {
            let stride = match tys[0].kind() {
                _ if name == "slice_get_unchecked" => cx.size(cx.deref_ty(ret)?)?,
                TyKind::RawPtr(t, _) => cx.size(t)?,
                _ => size()?,
            };
            let (Some(base), Some(local)) = (slot(&args[0]), slot(&args[1])) else { return Ok(None) };
            Ok(Some(vec![Op::Addr {
                d: d.clone(),
                p: Lp { base, steps: [Step::Deref, Step::Index { local, stride }].into() },
                fat: false,
            }]))
        }
        _ => Ok(None),
    }
}
