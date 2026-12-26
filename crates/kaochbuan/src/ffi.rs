//! Calls between the machine and compiled code, in both directions, following the System V x86-64 ABI.
//!
//! A function pointer of the machine is a real code address: a small "trampoline" that calls the
//! interpreter back. Compiled code can therefore call it, and the machine finds the original function from it.
use std::{
    arch::global_asm,
    collections::HashMap,
    ffi::CString,
    sync::{Mutex, OnceLock},
};

use hir_ty::{
    layout::Layout,
    next_solver::{Ty, TyKind},
};
use rustc_abi::{BackendRepr, Primitive, Scalar};
use rustc_type_ir::inherent::IntoKind;

use crate::{
    Res, bail,
    code::Entry,
    interp::{Fault, Handle},
    ty::Cx,
};

#[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
compile_error!("only Linux x86-64 is supported for now");

/// Registers of a call; after the call, the first two of each kind carry the result.
#[repr(C, align(16))]
pub struct Regs {
    int: [u64; 6],
    sse: [u128; 8],
    stack: *const u64,
    words: usize,
    target: usize,
}
// The assembly below writes these offsets in full.
const _: () = {
    use std::mem::offset_of;
    assert!(
        offset_of!(Regs, int) == 0
            && offset_of!(Regs, sse) == 48
            && offset_of!(Regs, stack) == 176
            && offset_of!(Regs, words) == 184
            && offset_of!(Regs, target) == 192
            && size_of::<Regs>() == 208
    );
};

global_asm!(r#"
.text
.p2align 4
.globl kao_exit
.hidden kao_exit
kao_exit:
    .cfi_startproc
    push rbp
    .cfi_def_cfa_offset 16
    .cfi_offset rbp, -16
    mov rbp, rsp
    .cfi_def_cfa_register rbp
    push rbx
    .cfi_offset rbx, -24
    push rbx
    mov rbx, rdi
    mov rcx, [rbx + 184]
    mov rsi, [rbx + 176]
    lea rax, [rcx * 8 + 15]
    and rax, -16
    sub rsp, rax
    mov rdi, rsp
    cld
    rep movsq
    movups xmm0, [rbx + 48]
    movups xmm1, [rbx + 64]
    movups xmm2, [rbx + 80]
    movups xmm3, [rbx + 96]
    movups xmm4, [rbx + 112]
    movups xmm5, [rbx + 128]
    movups xmm6, [rbx + 144]
    movups xmm7, [rbx + 160]
    mov rdi, [rbx]
    mov rsi, [rbx + 8]
    mov rdx, [rbx + 16]
    mov rcx, [rbx + 24]
    mov r8, [rbx + 32]
    mov r9, [rbx + 40]
    mov eax, 8
    call [rbx + 192]
    mov [rbx], rax
    mov [rbx + 8], rdx
    movups [rbx + 48], xmm0
    movups [rbx + 64], xmm1
    lea rsp, [rbp - 16]
    pop rbx
    pop rbx
    pop rbp
    .cfi_def_cfa rsp, 8
    ret
    .cfi_endproc
.p2align 4
.globl kao_enter
.hidden kao_enter
kao_enter:
    .cfi_startproc
    push rbp
    .cfi_def_cfa_offset 16
    .cfi_offset rbp, -16
    mov rbp, rsp
    .cfi_def_cfa_register rbp
    sub rsp, 208
    mov [rsp], rdi
    mov [rsp + 8], rsi
    mov [rsp + 16], rdx
    mov [rsp + 24], rcx
    mov [rsp + 32], r8
    mov [rsp + 40], r9
    movups [rsp + 48], xmm0
    movups [rsp + 64], xmm1
    movups [rsp + 80], xmm2
    movups [rsp + 96], xmm3
    movups [rsp + 112], xmm4
    movups [rsp + 128], xmm5
    movups [rsp + 144], xmm6
    movups [rsp + 160], xmm7
    lea rdx, [rbp + 16]
    mov [rsp + 176], rdx
    mov rdi, rax
    mov rsi, rsp
    call {called_back}
    mov rax, [rsp]
    mov rdx, [rsp + 8]
    movups xmm0, [rsp + 48]
    movups xmm1, [rsp + 64]
    leave
    .cfi_def_cfa rsp, 8
    ret
    .cfi_endproc
"#, called_back = sym called_back);
unsafe extern "C" {
    fn kao_exit(r: *mut Regs);
    fn kao_enter();
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Class {
    Int,
    /// Signed integer of less than 32 bits, to be extended.
    Signed,
    Sse,
}
#[derive(Clone, Copy, Debug)]
enum At {
    Int(u8),
    Sse(u8),
    Stack(u32),
}
/// Piece of an argument or of the result, and the register that carries it.
#[derive(Clone, Copy, Debug)]
struct Piece {
    arg: u32,
    off: u32,
    size: u32,
    class: Class,
    at: At,
    by_ref: bool,
}
#[derive(Debug)]
pub struct Sig {
    pieces: Vec<Piece>,
    sizes: Vec<usize>,
    ret: Vec<Piece>,
    ret_size: usize,
    sret: bool,
    words: usize,
}

fn scalar(s: &Scalar) -> Class {
    match s.primitive() {
        Primitive::Float(_) => Class::Sse,
        Primitive::Int(i, true) if i.size().bytes() < 4 => Class::Signed,
        _ => Class::Int,
    }
}

/// Class of each eight-byte word of a C aggregate.
fn classify<'db>(cx: &Cx<'db>, t: Ty<'db>, off: usize, out: &mut [Option<Class>; 2]) -> Res<()> {
    let l = cx.layout(t)?;
    if l.size.bytes() == 0 {
        return Ok(());
    }
    let mut put = |o: usize, c: Class| {
        let w = &mut out[(off + o) / 8];
        *w = Some(match (*w, c) {
            (None | Some(Class::Sse), Class::Sse) => Class::Sse,
            _ => Class::Int,
        });
    };
    let dl = cx.db.target_data_layout_or_default(cx.env.krate);
    match &l.backend_repr {
        BackendRepr::Scalar(s) if l.size.bytes() > 8 => match s.primitive() {
            Primitive::Int(..) => {
                put(0, Class::Int);
                put(8, Class::Int);
            }
            p => bail!("{p:?} in a C signature"),
        },
        BackendRepr::Scalar(s) => put(0, scalar(s)),
        BackendRepr::ScalarPair(a, b) => {
            let b_offset = a.size(dl).align_to(b.align(dl).abi);
            put(0, scalar(a));
            put(b_offset.bytes_usize(), scalar(b));
        }
        _ => match t.kind() {
            TyKind::Adt(a, args) if !a.is_enum() => {
                let v = match a.def_id() {
                    hir_def::AdtId::StructId(s) => s.into(),
                    hir_def::AdtId::UnionId(u) => u.into(),
                    _ => unreachable!(),
                };
                for i in 0..cx.field_count(v) {
                    classify(cx, cx.field_of(v, i, args), off + l.fields.offset(i as usize).bytes_usize(), out)?;
                }
            }
            TyKind::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    classify(cx, t, off + l.fields.offset(i).bytes_usize(), out)?;
                }
            }
            TyKind::Array(e, n) => {
                let s = cx.size(e)?;
                for i in 0..cx.len(n)? as usize {
                    classify(cx, e, off + i * s, out)?;
                }
            }
            _ => {
                for w in off / 8..(off + l.size.bytes_usize()).div_ceil(8) {
                    out[w] = Some(Class::Int);
                }
            }
        },
    }
    Ok(())
}

/// Pieces of a value: `None` if it goes through memory.
fn pieces<'db>(cx: &Cx<'db>, t: Ty<'db>, rust: bool, ret: bool) -> Res<Option<Vec<(u32, u32, Class)>>> {
    let l: &Layout = cx.layout(t)?;
    let n = l.size.bytes() as u32;
    if n == 0 {
        return Ok(Some(vec![]));
    }
    let dl = cx.db.target_data_layout_or_default(cx.env.krate);
    match &l.backend_repr {
        BackendRepr::Scalar(s) if n <= 8 => return Ok(Some(vec![(0, n, scalar(s))])),
        BackendRepr::SimdVector { .. } if n == 16 && !rust => return Ok(Some(vec![(0, 16, Class::Sse)])),
        BackendRepr::ScalarPair(a, b) if rust => {
            let b_offset = a.size(dl).align_to(b.align(dl).abi);
            return Ok(Some(vec![
                (0, a.size(dl).bytes() as u32, scalar(a)),
                (b_offset.bytes() as u32, b.size(dl).bytes() as u32, scalar(b)),
            ]));
        }
        _ => {}
    }
    if rust {
        // The Rust ABI is only safe here for scalars and large aggregates, passed by address.
        if n > if ret { 32 } else { 16 } {
            return Ok(None);
        }
        bail!("passing {t:?} through the Rust ABI");
    }
    if n > 16 {
        return Ok(None);
    }
    let mut w = [None; 2];
    classify(cx, t, 0, &mut w)?;
    w.iter()
        .zip([0, 8])
        .filter(|(_, off)| *off < n)
        .map(|(c, off)| {
            Ok((
                off,
                (n - off).min(8),
                c.ok_or_else(|| format!("passing {t:?} to C: nothing but padding at offset {off}"))?,
            ))
        })
        .collect::<Res<Vec<_>>>()
        .map(Some)
}

fn on_stack(words: &mut u32, arg: u32, off: u32, size: u32, class: Class, by_ref: bool) -> Piece {
    let at = At::Stack(*words);
    *words += size.div_ceil(8);
    Piece { arg, off, size, class, at, by_ref }
}

impl Sig {
    pub fn new<'db>(cx: &Cx<'db>, args: &[Ty<'db>], ret: Ty<'db>, rust: bool) -> Res<Sig> {
        let (mut int, mut sse, mut words) = (0u8, 0u8, 0u32);
        let mut s = Sig { pieces: vec![], sizes: vec![], ret: vec![], ret_size: 0, sret: false, words: 0 };
        if !ret.is_never() {
            s.ret_size = cx.size(ret)?;
            match pieces(cx, ret, rust, true)? {
                None => {
                    s.sret = true;
                    int = 1;
                }
                Some(p) => {
                    let (mut i, mut f) = (0, 0);
                    for (off, size, class) in p {
                        let at = if class == Class::Sse {
                            f += 1;
                            At::Sse(f - 1)
                        } else {
                            i += 1;
                            At::Int(i - 1)
                        };
                        s.ret.push(Piece { arg: 0, off, size, class, at, by_ref: false });
                    }
                }
            }
        }
        for (a, t) in args.iter().enumerate() {
            let arg = a as u32;
            let size = cx.size(*t)?;
            s.sizes.push(size);
            match pieces(cx, *t, rust, false)? {
                None if rust => {
                    if int < 6 {
                        int += 1;
                        s.pieces.push(Piece {
                            arg,
                            off: 0,
                            size: 8,
                            class: Class::Int,
                            at: At::Int(int - 1),
                            by_ref: true,
                        });
                    } else {
                        let p = on_stack(&mut words, arg, 0, 8, Class::Int, true);
                        s.pieces.push(p);
                    }
                }
                None => {
                    if cx.layout(*t)?.align.bytes() > 8 {
                        bail!("argument {t:?} aligned on the stack");
                    }
                    let p = on_stack(&mut words, arg, 0, size as u32, Class::Int, false);
                    s.pieces.push(p);
                }
                Some(p) => {
                    let (ni, nf) = (
                        p.iter().filter(|p| p.2 != Class::Sse).count() as u8,
                        p.iter().filter(|p| p.2 == Class::Sse).count() as u8,
                    );
                    // In C, an aggregate goes entirely in registers or entirely on the stack.
                    let fits = int + ni <= 6 && sse + nf <= 8;
                    // On the stack, an `i128` starts at a multiple of 16.
                    if !fits && !rust && cx.layout(*t)?.align.bytes() > 8 {
                        words = words.next_multiple_of(2);
                    }
                    for (off, size, class) in p {
                        let reg = if class == Class::Sse {
                            if (fits || rust) && sse < 8 {
                                sse += 1;
                                Some(At::Sse(sse - 1))
                            } else {
                                None
                            }
                        } else if (fits || rust) && int < 6 {
                            int += 1;
                            Some(At::Int(int - 1))
                        } else {
                            None
                        };
                        let p = match reg {
                            Some(at) => Piece { arg, off, size, class, at, by_ref: false },
                            None => on_stack(&mut words, arg, off, size, class, false),
                        };
                        s.pieces.push(p);
                    }
                }
            }
        }
        s.words = words as usize;
        Ok(s)
    }

    /// Calls `target`; `a` gives the address of each argument.
    pub unsafe fn call(&self, m: Handle, target: usize, a: &[*mut u8], d: *mut u8) -> Res<()> {
        unsafe {
            let mut r = Regs { int: [0; 6], sse: [0; 8], stack: std::ptr::null(), words: self.words, target };
            let mut stack = vec![0u64; self.words];
            for p in &self.pieces {
                let s = if p.by_ref {
                    (&raw const a[p.arg as usize]) as *const u8
                } else {
                    a[p.arg as usize].add(p.off as usize) as *const u8
                };
                match p.at {
                    At::Int(i) => r.int[i as usize] = word(s, p),
                    At::Sse(i) => std::ptr::copy(s, (&raw mut r.sse[i as usize]) as *mut u8, p.size as usize),
                    At::Stack(w) => {
                        if p.size <= 8 {
                            stack[w as usize] = word(s, p);
                        } else {
                            std::ptr::copy(s, stack.as_mut_ptr().add(w as usize) as *mut u8, p.size as usize);
                        }
                    }
                }
            }
            if self.sret {
                r.int[0] = d as u64;
            }
            r.stack = stack.as_ptr();
            m.get().outside(|| kao_exit(&mut r));
            if !self.sret {
                for p in &self.ret {
                    let s = match p.at {
                        At::Int(i) => (&raw const r.int[i as usize]) as *const u8,
                        At::Sse(i) => (&raw const r.sse[i as usize]) as *const u8,
                        At::Stack(_) => unreachable!(),
                    };
                    std::ptr::copy(s, d.add(p.off as usize), p.size as usize);
                }
            }
            let t = m.get().thread();
            match t.failed.take() {
                Some(Fault::Error(e)) => Err(e),
                Some(Fault::Panic(p)) => Err(format!("panic through a C function: {p}")),
                Some(Fault::Exit(c)) => {
                    t.exiting.set(Some(c));
                    Err("exit".into())
                }
                None => Ok(()),
            }
        }
    }
}
unsafe fn word(s: *const u8, p: &Piece) -> u64 {
    let v = unsafe { crate::interp::load(s, p.size as u8) };
    if p.class == Class::Signed { crate::interp::sext(v, p.size as u8) as i32 as u32 as u64 } else { v as u64 }
}

/// Function of the machine as seen by compiled code.
pub struct Callback {
    machine: Handle,
    pub entry: *const Entry<'static>,
    sig: Res<Sig>,
}

unsafe extern "C" fn called_back(c: *const Callback, r: *mut Regs) {
    unsafe {
        let (c, r) = (&*c, &mut *r);
        let m = c.machine.get();
        let sret = r.int[0] as *mut u8;
        let done = match &c.sig {
            Err(e) => Err(Fault::Error(format!("callback impossible from compiled code: {e}"))),
            Ok(s) => {
                let mut store: Vec<u128> =
                    vec![0; s.sizes.iter().map(|n| n.div_ceil(16)).sum::<usize>() + s.ret_size.div_ceil(16)];
                let mut at = 0;
                let mut a: Vec<*const u8> = s
                    .sizes
                    .iter()
                    .map(|n| {
                        at += n.div_ceil(16);
                        store.as_mut_ptr().add(at - n.div_ceil(16)) as *const u8
                    })
                    .collect();
                let out = if s.sret { sret } else { store.as_mut_ptr().add(at) as *mut u8 };
                for p in &s.pieces {
                    let v = match p.at {
                        At::Int(i) => (&raw const r.int[i as usize]) as *const u8,
                        At::Sse(i) => (&raw const r.sse[i as usize]) as *const u8,
                        At::Stack(w) => r.stack.add(w as usize) as *const u8,
                    };
                    if p.by_ref {
                        a[p.arg as usize] = *(v as *const *const u8);
                    } else {
                        std::ptr::copy(v, (a[p.arg as usize] as *mut u8).add(p.off as usize), p.size as usize);
                    }
                }
                let done = m.inside(|| m.exec(&*c.entry, &a, out));
                for p in &s.ret {
                    let v = out.add(p.off as usize) as *const u8;
                    match p.at {
                        At::Int(i) => r.int[i as usize] = word(v, p),
                        At::Sse(i) => {
                            r.sse[i as usize] = 0;
                            std::ptr::copy(v, (&raw mut r.sse[i as usize]) as *mut u8, p.size as usize);
                        }
                        At::Stack(_) => unreachable!(),
                    }
                }
                if s.sret {
                    r.int[0] = sret as u64;
                }
                done
            }
        };
        if let Err(f) = done {
            // Unwinding through C is not possible: the error comes out when the native call returns.
            r.int = [0; 6];
            r.sse = [0; 8];
            m.fail(f);
        }
    }
}

const REGION: usize = 256 << 20;
const HALF: usize = 64 << 10;
struct Traps {
    base: usize,
    used: usize,
}
fn traps() -> &'static (usize, Mutex<Traps>) {
    static T: OnceLock<(usize, Mutex<Traps>)> = OnceLock::new();
    T.get_or_init(|| {
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                REGION,
                libc::PROT_NONE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        assert!(p != libc::MAP_FAILED, "reserving the trampolines");
        (p as usize, Mutex::new(Traps { base: p as usize, used: 0 }))
    })
}
/// Creates a trampoline. The code is identical for all: it reads its target in the neighboring data page,
/// so that no page is both writable and executable.
fn trap(c: &'static Callback) -> usize {
    let mut t = traps().1.lock().unwrap();
    let (chunk, slot) = (t.used / (HALF / 16), t.used % (HALF / 16));
    let code = t.base + chunk * 2 * HALF;
    assert!((chunk + 1) * 2 * HALF <= REGION, "too many function pointers");
    unsafe {
        if slot == 0 {
            assert_eq!(libc::mprotect(code as *mut _, 2 * HALF, libc::PROT_READ | libc::PROT_WRITE), 0);
            for i in 0..HALF / 16 {
                let p = (code + i * 16) as *mut u8;
                // mov rax, [rip + data] ; jmp [rip + data + 8]
                std::ptr::copy([0x48u8, 0x8B, 0x05].as_ptr(), p, 3);
                (p.add(3) as *mut u32).write_unaligned((HALF - 7) as u32);
                std::ptr::copy([0xFFu8, 0x25].as_ptr(), p.add(7), 2);
                (p.add(9) as *mut u32).write_unaligned((HALF + 8 - 13) as u32);
                std::ptr::write_bytes(p.add(13), 0xCC, 3);
            }
            assert_eq!(libc::mprotect(code as *mut _, HALF, libc::PROT_READ | libc::PROT_EXEC), 0);
        }
        let data = (code + slot * 16 + HALF) as *mut usize;
        *data = c as *const _ as usize;
        *data.add(1) = kao_enter as *const () as usize;
    }
    t.used += 1;
    code + slot * 16
}
/// For the machine code to do the work of `entry_of` itself: start and size of the area, distance
/// to the data, place of the function in it.
pub fn decoder() -> [usize; 4] {
    [traps().0, REGION, HALF, std::mem::offset_of!(Callback, entry)]
}
/// Function of the machine behind a code address, if it is a trampoline.
#[inline]
pub fn entry_of<'db>(p: usize) -> Option<&'db Entry<'db>> {
    let base = traps().0;
    if p.wrapping_sub(base) >= REGION {
        return None;
    }
    unsafe { Some(&*(**((p + HALF) as *const *const Callback)).entry.cast::<Entry<'db>>()) }
}

/// Trampolines already created by the machine.
#[derive(Default)]
pub struct Pointers(HashMap<usize, usize>);
impl Pointers {
    pub fn get<'db>(&mut self, m: Handle, e: &'db Entry<'db>, sig: impl FnOnce() -> Res<Sig>) -> usize {
        *self.0.entry(e as *const _ as usize).or_insert_with(|| {
            trap(Box::leak(Box::new(Callback {
                machine: m,
                entry: (&raw const *e).cast::<Entry<'static>>(),
                sig: sig(),
            })))
        })
    }
}

/// Signature of a function pointer type.
pub fn sig_of<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Sig> {
    let TyKind::FnPtr(_, header) = t.kind() else { bail!("function pointer expected") };
    let abi = format!("{:?}", header.abi());
    let sig = cx.open(t.callable_sig(cx.it()).ok_or("pointer signature")?);
    let args: Vec<_> = sig.inputs().iter().map(|t| cx.norm(*t)).collect();
    Sig::new(cx, &args, cx.norm(sig.output()), abi.starts_with("Rust"))
}

pub fn symbol(name: &str) -> Option<usize> {
    // The glibc puts these functions in each binary (`libc_nonshared.a`), not in the shared object: `dlsym` does not
    // find them. Ours do the same thing.
    unsafe extern "C" {
        fn at_quick_exit(f: extern "C" fn()) -> libc::c_int;
    }
    match name {
        "pthread_atfork" => return Some(libc::pthread_atfork as *const () as usize),
        "atexit" => return Some(libc::atexit as *const () as usize),
        "at_quick_exit" => return Some(at_quick_exit as *const () as usize),
        _ => {}
    }
    let c = CString::new(name).ok()?;
    let p = unsafe { libc::dlsym(libc::RTLD_DEFAULT, c.as_ptr()) };
    (!p.is_null()).then_some(p as usize)
}
