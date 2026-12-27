//! kaochbuan: an IL to run Rust without compiling it (see docs/adr/0001).
//!
//! `lower` translates a body typed by rust-analyzer to generic IL, `elaborate` makes the
//! conditional drops explicit, `code` instantiates the IL (types, offsets, calls)
//! and `interp` runs it. `opt` and `fast` speed up the hot functions.
pub mod bridge;
mod check;
mod code;
mod coroutine;
pub mod depend;
mod elaborate;
mod fast;
mod ffi;
pub mod find;
pub mod harness;
pub mod il;
mod interp;
mod intrinsics;
mod jit;
pub mod last;
mod layout;
mod libs;
mod lower;
mod macros;
pub mod memory;
pub mod names;
mod opt;
#[cfg(test)]
mod passes;
pub mod prepare;
pub mod project;
pub mod reload;
#[cfg(test)]
mod scalars;
mod shims;
pub mod signal;
mod simd;
mod source;
mod startup;
mod steps;
mod sync;
pub mod texts;
mod ty;
mod type_name;

pub use interp::{Fault, Machine, traps};
pub use jit::settle;
pub use libs::included;

/// Thread able to go through rust-analyzer, which is recursive, or to run a program: large stack, reserved but not used.
pub fn deep_thread(name: &str) -> std::thread::Builder {
    std::thread::Builder::new().name(name.into()).stack_size(1 << 30)
}

/// Error message: construct outside the current scope, or internal inconsistency.
pub type Res<T> = Result<T, String>;

macro_rules! bail { ($($t:tt)*) => { return Err(format!($($t)*)) }; }
pub(crate) use bail;
