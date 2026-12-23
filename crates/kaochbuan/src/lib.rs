//! kaochbuan : un IL pour exécuter Rust sans le compiler (voir docs/adr/0001).
//!
//! `lower` traduit un corps typé par rust-analyzer en IL générique, `elaborate` rend les
//! destructions conditionnelles explicites, `code` instancie l'IL (types, offsets, appels)
//! et `interp` l'exécute.
mod code;
mod elaborate;
pub mod il;
mod interp;
mod intrinsics;
mod layout;
mod lower;
mod shims;
mod ty;

pub use interp::{Fault, Machine};

/// Message d'erreur : construction hors du périmètre actuel, ou incohérence interne.
pub type Res<T> = Result<T, String>;

macro_rules! bail { ($($t:tt)*) => { return Err(format!($($t)*)) }; }
pub(crate) use bail;
