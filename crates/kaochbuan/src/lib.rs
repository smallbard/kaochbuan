//! kaochbuan : un IL pour exécuter Rust sans le compiler (voir docs/adr/0001).
//!
//! `lower` traduit un corps typé par rust-analyzer en IL générique, `elaborate` rend les
//! destructions conditionnelles explicites, `code` instancie l'IL (types, offsets, appels)
//! et `interp` l'exécute. `opt` et `fast` accélèrent les fonctions chaudes.
pub mod bridge;
mod code;
mod coroutine;
mod elaborate;
mod fast;
mod ffi;
mod simd;
mod sync;
mod find;
pub mod il;
mod interp;
mod intrinsics;
mod jit;
mod layout;
mod libs;
mod lower;
mod macros;
pub mod last;
pub mod memory;
pub mod names;
mod opt;
pub mod project;
pub mod reload;
pub mod signal;
mod shims;
mod ty;

pub use interp::{Fault, Machine};
pub use jit::settle;
pub use libs::included;

/// Message d'erreur : construction hors du périmètre actuel, ou incohérence interne.
pub type Res<T> = Result<T, String>;

macro_rules! bail { ($($t:tt)*) => { return Err(format!($($t)*)) }; }
pub(crate) use bail;
