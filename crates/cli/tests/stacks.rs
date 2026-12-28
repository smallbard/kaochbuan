//! Deep recursions, and programs that change stack.
mod common;

use common::{Sample, text};

/// What `stacker` does, on the native functions of `psm`. They are not linked here: the machine has its own.
const GROW: &str = r##"
use std::{cell::Cell, hint::black_box, panic::{AssertUnwindSafe, catch_unwind, resume_unwind}};
unsafe extern "sysv64" {
    fn rust_psm_stack_pointer() -> *mut u8;
    fn rust_psm_on_stack(data: usize, ret: usize, f: unsafe extern "sysv64" fn(usize, usize), sp: *mut u8);
}
thread_local! { static LIMIT: Cell<usize> = Cell::new(pointer() - (1 << 20)); static GROWN: Cell<u32> = Cell::new(0); }
fn pointer() -> usize { unsafe { rust_psm_stack_pointer() as usize } }
fn remaining() -> usize { pointer().saturating_sub(LIMIT.get()) }
fn grow<R>(size: usize, f: impl FnOnce() -> R) -> R {
    let (mut f, mut r) = (Some(f), None);
    let mut call = || r = Some(catch_unwind(AssertUnwindSafe(f.take().unwrap())));
    let mut call: &mut dyn FnMut() = &mut call;
    unsafe extern "sysv64" fn run(data: usize, _: usize) { unsafe { (*(data as *mut &mut dyn FnMut()))() } }
    let stack = Vec::<u8>::with_capacity(size);
    let old = LIMIT.replace(stack.as_ptr() as usize);
    GROWN.set(GROWN.get() + 1);
    unsafe { rust_psm_on_stack(&raw mut call as usize, 0, run, ((stack.as_ptr() as usize + size) & !15) as *mut u8); }
    LIMIT.set(old);
    r.unwrap().unwrap_or_else(|p| resume_unwind(p))
}
fn enough<R>(f: impl FnOnce() -> R) -> R { if remaining() < 100_000 { grow(1 << 20, f) } else { f() } }
"##;

fn run(name: &str, main: &str) -> (String, String) {
    let p = Sample::program(name, main);
    let o = p.kaochbuan(&["run", "--quiet"]).output().unwrap();
    (text(&o.stdout).into_owned(), text(&o.stderr).into_owned())
}

/// Several hundred stacks one inside the other: far more than those of the machine and of the host.
#[test]
fn stacks_that_grow() {
    let main = r##"
#[inline(never)]
fn down(n: u64) -> u64 { let a = black_box([n; 32]); if n == 0 { 0 } else { enough(|| down(n - 1)) + a[31] - n + 1 } }
fn fails(n: u64) -> u64 { if n == 0 { panic!("at the bottom") } else { enough(|| fails(n - 1)) + 1 } }
fn main() {
    println!("{}", down(700_000));
    println!("{}", GROWN.get() > 100);
    println!("{}", std::thread::spawn(|| down(300_000)).join().unwrap());
    let r = catch_unwind(|| fails(30_000));
    println!("{}", r.unwrap_err().downcast_ref::<&str>().unwrap());
    // Everything is back in place.
    let before = remaining();
    println!("{} {}", grow(1 << 16, || remaining() < 1 << 16), remaining() == before);
    println!("{}", grow(1 << 20, || std::thread::spawn(|| down(1000)).join().unwrap()));
}
"##;
    let (out, err) = run("stacks-grow", &format!("{GROW}{main}"));
    assert_eq!(out, "700000\ntrue\n300000\nat the bottom\ntrue true\n1000\n", "{err}");
}

/// A program that measures its stack to stop in time.
#[test]
fn stack_that_goes_down() {
    let main = r##"
fn count(n: u64) -> u64 { if remaining() < 500_000 { n } else { count(black_box(n) + 1) } }
fn main() { println!("{}", count(0) > 100); }
"##;
    let (out, err) = run("stacks-down", &format!("{GROW}{main}"));
    assert_eq!(out, "true\n", "{err}");
}

/// The size that the program asks for a thread counts; without end, the recursion is an error.
#[test]
fn size_of_a_thread() {
    let (out, err) = run(
        "stacks-size",
        r##"
#[inline(never)]
fn down(n: u64) -> u64 { let a = std::hint::black_box([n; 64]); if n == 0 { 0 } else { down(n - 1) + a[63] - n + 1 } }
fn main() {
    println!("{}", std::thread::Builder::new().stack_size(1 << 30).spawn(|| down(500_000)).unwrap().join().unwrap());
    println!("{}", down(u64::MAX));
}
"##,
    );
    assert_eq!(out, "500000\n", "{err}");
    assert!(err.contains("stack exhausted"), "{err}");
}
