//! The stacks of a thread. The frames of the program are in a stack of the machine, which grows upwards; the machine itself
//! uses that of the host, where an interpreted call takes nothing.
//!
//! A program can ask how much stack remains, and continue on another one, as `stacker` does through the native functions of
//! `psm`. The stack of the host would mislead it: these functions are replaced by those of this module, which follow the
//! frames of the program.
use std::{arch::global_asm, cell::Cell};

use crate::runtime::sync::current;

/// Smallest stack for the frames of a thread.
const LEAST: usize = 64 << 20;
/// How much larger than compiled ones the frames can be.
const LARGER: usize = 4;
/// Stack for the frames after a change of stack. Only what is used takes memory: the program says where the stack that it
/// gives starts, but not its size.
const NEXT: usize = 1 << 30;
/// Stack of the host given when little of the current one remains.
const HOST: usize = 16 << 20;
const PAGE: usize = 4096;
/// Room left after the frames: a direct call writes its arguments before the function that receives them looks at what
/// remains. The arguments of these calls take less.
pub const MARGIN: usize = 64 << 10;

/// Memory that only exists once used.
struct Area {
    start: usize,
    size: usize,
}
impl Area {
    fn new(size: usize) -> Option<Area> {
        unsafe {
            let p = libc::mmap(
                std::ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            );
            (p != libc::MAP_FAILED).then_some(Area { start: p as usize, size })
        }
    }
    /// Without the large pages, of which a stack often uses only the start.
    fn small_pages(self) -> Area {
        unsafe {
            libc::madvise(self.start as *mut _, self.size, libc::MADV_NOHUGEPAGE);
        }
        self
    }
}
impl Drop for Area {
    fn drop(&mut self) {
        unsafe {
            libc::munmap(self.start as *mut _, self.size);
        }
    }
}

/// Where the current thread is in its stacks. The machine code reads some fields directly.
pub struct Stacks {
    /// First free byte for the frames, start and end of their stack.
    pub sp: Cell<usize>,
    pub start: Cell<usize>,
    pub end: Cell<usize>,
    /// Below this, the machine code refuses direct calls: too little stack would remain for the host.
    pub low: Cell<usize>,
    /// What the program sees as the stack pointer when no frame is in the stack.
    top: Cell<usize>,
    _own: Area,
}
impl Stacks {
    pub fn new() -> Stacks {
        let (host, size) = host();
        let own = Area::new(size.saturating_mul(LARGER).max(LEAST))
            .or_else(|| Area::new(LEAST))
            .expect("interpretation stack");
        Stacks {
            sp: Cell::new(own.start),
            start: Cell::new(own.start),
            end: Cell::new(own.start + own.size - MARGIN),
            // A quarter remains for translation. Unknown stack: never a direct call.
            low: Cell::new(if size == 0 { usize::MAX } else { host + size / 4 }),
            top: Cell::new(host + size.min(own.size)),
            _own: own,
        }
    }
    /// This thread runs `main`. The stack of the host is then far larger than that of a program: an endless recursion must
    /// not fill the memory.
    pub fn of_main(&self) {
        let (host, size) = host();
        self.top.set(host + size.min(LEAST));
        self.end.set(self.start.get() + LEAST - MARGIN);
    }
    /// The stack pointer that the program would have: it goes down as its frames take place.
    fn pointer(&self) -> usize {
        self.top.get().wrapping_sub(self.sp.get() - self.start.get()) & !15
    }
}

/// Start and size of the stack of the host.
fn host() -> (usize, usize) {
    unsafe {
        let mut a: libc::pthread_attr_t = std::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut a) != 0 {
            return (0, 0);
        }
        let (mut p, mut n) = (std::ptr::null_mut(), 0);
        libc::pthread_attr_getstack(&a, &mut p, &mut n);
        libc::pthread_attr_destroy(&mut a);
        (p as usize, n)
    }
}

global_asm!(
    r#"
.text
.p2align 4
.globl kao_switch
.hidden kao_switch
kao_switch:
    .cfi_startproc
    push rbp
    .cfi_def_cfa_offset 16
    .cfi_offset rbp, -16
    mov rbp, rsp
    .cfi_def_cfa_register rbp
    mov rsp, rcx
    call rdx
    mov rsp, rbp
    pop rbp
    .cfi_def_cfa rsp, 8
    ret
    .cfi_endproc
"#
);
type Callback = extern "C" fn(usize, usize);
unsafe extern "C" {
    /// `f(a, b)`, on the stack of the host that ends at `sp`.
    fn kao_switch(a: usize, b: usize, f: Callback, sp: usize);
}

/// Replaces `rust_psm_stack_pointer`.
extern "C" fn stack_pointer() -> usize {
    current().stacks.pointer()
}
/// Replaces `rust_psm_on_stack`: `f(a, b)`, on the stack of the program that ends at `sp`.
extern "C" fn on_stack(a: usize, b: usize, f: Callback, sp: usize) {
    let t = current();
    // Without memory for another one, the current one continues.
    let Some(next) = Area::new(NEXT).map(Area::small_pages) else { return f(a, b) };
    let s = &t.stacks;
    let here = 0u8;
    let more = if (&raw const here as usize) < s.low.get() { Area::new(HOST).map(Area::small_pages) } else { None };
    let old = [&s.sp, &s.start, &s.end, &s.top, &s.low].map(|c| (c, c.get()));
    s.sp.set(next.start);
    s.start.set(next.start);
    s.end.set(next.start + next.size - MARGIN);
    s.top.set(sp);
    match &more {
        Some(h) => unsafe {
            libc::mprotect(h.start as *mut _, PAGE, libc::PROT_NONE);
            s.low.set(h.start + h.size / 4);
            kao_switch(a, b, f, h.start + h.size);
        },
        None => f(a, b),
    }
    for (c, v) in old {
        c.set(v);
    }
}

/// The function of this module that replaces a native one.
pub fn replaced(name: &str) -> Option<usize> {
    match name {
        "rust_psm_stack_pointer" => Some(stack_pointer as *const () as usize),
        "rust_psm_on_stack" => Some(on_stack as *const () as usize),
        _ => None,
    }
}
