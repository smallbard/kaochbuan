//! Intrinsics and functions of the allocator, implemented by the machine.
// An operand is read where it is, perhaps in a `packed` structure: nothing is aligned.
macro_rules! ptr {
    ($a:expr) => {
        ($a as *const *mut u8).read_unaligned()
    };
}
macro_rules! us {
    ($a:expr) => {
        ($a as *const usize).read_unaligned()
    };
}

mod atomics;
mod memory;
mod numbers;
mod system;
mod types;

use std::rc::Rc;

use atomics::atomic_size;

use hir_ty::next_solver::{GenericArgs, Ty, TyKind};
use rustc_type_ir::inherent::IntoKind;

use crate::{
    Res,
    codegen::{
        bytecode::{Direct, Int, Lp, NativeFn, Op, Step, Val},
        generate::num,
        simd,
        values::{Kind, wr},
    },
    il::{Bin, ty::Cx},
    runtime::machine::Machine,
};

/// For the allocator, the size and the alignment are valid: the standard library made sure of it.
pub fn direct<'db>(
    cx: &Cx<'db>,
    name: &str,
    ga: GenericArgs<'db>,
    tys: &[Ty<'db>],
    ret: Ty<'db>,
) -> Res<Option<Direct>> {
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
    let int = |op: Int| -> Res<Option<Direct>> {
        let t = num(cx, tys[0])?;
        Ok((matches!(t.kind, Kind::U | Kind::I) && matches!(t.size, 1 | 2 | 4 | 8)).then_some(Direct::Int(op, t)))
    };
    Ok(Some(match name {
        "ctpop" => return int(Int::Ones),
        "ctlz" | "ctlz_nonzero" => return int(Int::LeadingZeros),
        "cttz" | "cttz_nonzero" => return int(Int::TrailingZeros),
        "bswap" => return int(Int::SwapBytes),
        "bitreverse" => return int(Int::ReverseBits),
        "rotate_left" => return int(Int::RotateLeft),
        "rotate_right" => return int(Int::RotateRight),
        "saturating_add" => return int(Int::Saturating(Bin::Add)),
        "saturating_sub" => return int(Int::Saturating(Bin::Sub)),
        "three_way_compare" => return int(Int::Order),
        "ptr_mask" => return int(Int::And),
        "ptr_offset_from" | "ptr_offset_from_unsigned" => Direct::Distance(size()?.max(1)),
        "compare_bytes" => Direct::Order,
        "raw_eq" => Direct::Equal(size()?),
        "write_bytes" => Direct::Fill(size()?),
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
        _ => return simd::direct(cx, name, tys, ret),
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

/// Arguments of an intrinsic: its name, its generic arguments, the types of its parameters and of its result.
struct Call<'a, 'db> {
    m: &'a Machine<'db>,
    cx: &'a Cx<'db>,
    name: &'a str,
    /// First type among the generic arguments.
    first: Option<Ty<'db>>,
    tys: &'a [Ty<'db>],
    ret: Ty<'db>,
}
impl<'db> Call<'_, 'db> {
    fn ty(&self) -> Res<Ty<'db>> {
        self.first.ok_or_else(|| format!("{}: type expected", self.name))
    }
    fn size(&self) -> Res<usize> {
        self.cx.size(self.ty()?)
    }
}
fn konst(v: u128, n: usize) -> NativeFn {
    Rc::new(move |_, d| {
        unsafe { wr(d, v, n as u8) };
        Ok(())
    })
}
fn nop() -> NativeFn {
    Rc::new(|_, _| Ok(()))
}

/// `None`: no implementation here, the fallback body of the library is used.
pub fn native<'db>(
    m: &Machine<'db>,
    name: &str,
    ga: GenericArgs<'db>,
    tys: &[Ty<'db>],
    ret: Ty<'db>,
) -> Res<Option<NativeFn>> {
    let first = ga.as_slice().iter().find_map(|a| a.ty());
    let c = Call { m, cx: &m.cx, name, first, tys, ret };
    // Each name belongs to only one of these families.
    for family in [types::native, memory::native, numbers::native, atomics::native, system::native] {
        if let Some(f) = family(&c)? {
            return Ok(Some(f));
        }
    }
    simd::native(c.cx, name, tys, ret)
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
                    Val::P(p) => Val::P(crate::codegen::opt::at(p, 8)),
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
            Ok(apart.then(|| vec![first, Op::Copy { d: crate::codegen::opt::at(d, 8), s: args[1].clone(), n: 8 }]))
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
            let (o0, o1) = (
                crate::codegen::generate::field_off(cx, ret, None, 0)?,
                crate::codegen::generate::field_off(cx, ret, None, 1)?,
            );
            Ok(Some(vec![Op::Checked {
                op,
                t,
                u: t,
                d: crate::codegen::opt::at(d, o0),
                f: crate::codegen::opt::at(d, o1),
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
