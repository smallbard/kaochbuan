//! Allocator, threads, signals and system calls: what the machine does in place of the libc.
use std::rc::Rc;

use super::{Call, konst, nop, raw_syscall, us_w};
use crate::{
    Res,
    codegen::bytecode::NativeFn,
    runtime::{machine::Handle, signal, sync},
};

pub fn native<'db>(c: &Call<'_, 'db>) -> Res<Option<NativeFn>> {
    let &Call { m, cx, name, tys, ret, .. } = c;
    Ok(Some(match name {
        // Returns the payload put in a box by the unwinding.
        "__rust_panic_cleanup" => Rc::new(|a, d| unsafe {
            (d as *mut [usize; 2]).write_unaligned(*Box::from_raw(ptr!(a[0]) as *mut [usize; 2]));
            Ok(())
        }),
        "__rust_no_alloc_shim_is_unstable_v2" | "const_deallocate" => nop(),
        "abort" | "unreachable" => {
            let n = name.to_owned();
            Rc::new(move |_, _| Err(format!("{n}() executed")))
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
            let h = Handle::new(m);
            Rc::new(move |a, d| unsafe {
                (d as *mut i32).write_unaligned(sync::create(h, a));
                Ok(())
            })
        }
        "pthread_key_create" => {
            let h = Handle::new(m);
            Rc::new(move |a, d| unsafe {
                let r = libc::pthread_key_create((a[0] as *const *mut libc::pthread_key_t).read_unaligned(), None);
                if r == 0 && us!(a[1]) != 0 {
                    h.get().program.add_key(*(a[0] as *const *const libc::pthread_key_t).read_unaligned(), us!(a[1]));
                }
                (d as *mut i32).write_unaligned(r);
                Ok(())
            })
        }
        "pthread_key_delete" => {
            let h = Handle::new(m);
            Rc::new(move |a, d| unsafe {
                let k = (a[0] as *const libc::pthread_key_t).read_unaligned();
                h.get().program.forget_key(k);
                (d as *mut i32).write_unaligned(libc::pthread_key_delete(k));
                Ok(())
            })
        }
        "exit" => {
            let h = Handle::new(m);
            Rc::new(move |a, _| {
                let m = h.get();
                if m.live && m.program.in_main() {
                    m.thread().exiting.set(Some(unsafe { (a[0] as *const i32).read_unaligned() }));
                    return Err("exit".into());
                }
                m.outside(|| {
                    h.get().finish_thread();
                    unsafe { libc::exit((a[0] as *const i32).read_unaligned()) }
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
            (d as *mut i32)
                .write_unaligned(libc::pthread_attr_setstacksize(ptr!(a[0]) as *mut _, us!(a[1]).max(256 << 20)));
            Ok(())
        }),
        n if raw_syscall(n) => {
            let (h, count) = (Handle::new(m), tys.len());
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
            (d as *mut i32).write_unaligned(signal::action(
                (a[0] as *const i32).read_unaligned(),
                ptr!(a[1]) as *const _,
                ptr!(a[2]) as *mut _,
            ));
            Ok(())
        }),
        "signal" => Rc::new(|a, d| unsafe {
            us_w(d, signal::simple((a[0] as *const i32).read_unaligned(), us!(a[1])));
            Ok(())
        }),
        _ => return Ok(None),
    }))
}
