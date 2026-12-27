//! kaochbuan: an IL to run Rust without compiling it (see docs/adr/0001).
//!
//! A function goes through these components, from the first to the last:
//! - `front` loads the project in rust-analyzer, which types its bodies;
//! - `il` translates a typed body to generic IL, and makes the conditional drops explicit;
//! - `codegen` instantiates the IL as bytecode, then optimizes it and compiles it to machine code if it is hot;
//! - `runtime` runs it: the machine asks for the code of a function at its first call.
//!
//! `reload` replaces the modified functions of a running machine, and recognizes what another version of a project can keep.
mod codegen;
mod front;
mod il;
pub mod reload;
mod runtime;

pub use codegen::jit::settle;
pub use front::{find, harness, names, project, texts};
pub use reload::depend;
pub use runtime::{
    diagnostics::traps,
    libs::included,
    machine::{Fault, Machine},
    memory, signal,
};

/// Thread able to go through rust-analyzer, which is recursive, or to run a program: large stack, reserved but not used.
pub fn deep_thread(name: &str) -> std::thread::Builder {
    std::thread::Builder::new().name(name.into()).stack_size(1 << 30)
}

/// Error message: construct outside the current scope, or internal inconsistency.
pub type Res<T> = Result<T, String>;

macro_rules! bail { ($($t:tt)*) => { return Err(format!($($t)*)) }; }
pub(crate) use bail;
