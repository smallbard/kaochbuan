//! From the IL to code that runs: bytecode, its optimization, and its compilation to machine code.
//!
//! `generate` instantiates the IL (types, offsets, calls) as `bytecode`; `opt` and `fast` speed up the hot functions, and `jit`
//! compiles those that stay hot.
pub mod abi;
pub mod bytecode;
pub mod fast;
pub mod generate;
pub mod intrinsics;
pub mod jit;
pub mod ops;
pub mod opt;
#[cfg(test)]
pub mod scalars;
pub mod shared;
pub mod simd;
pub mod steps;
pub mod values;
