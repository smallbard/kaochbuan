# Patched copies of rust-analyzer

Crates from rust-analyzer 2026-12-21 (commit `93f4803`), without their tests, wired in through `[patch]` in `Cargo.toml`. To
be redone at each version change; `grep -rn "kaochbuan:" vendor` shows the fixes.

| Crate | Fix |
|---|---|
| `hir-def` | The constructor of a tuple struct disappeared when the struct and its fields were restricted to two different modules (`pub(in super::super) struct S(pub(super) u8)`) |
| `hir-def` | A type named by a 2.0 macro (`pub macro weak(…)`) was not looked up in the module that defines the macro: `std::process::Command` could not be translated |
| `hir-expand` | `include_bytes!` did not read the file, and `include_str!` returned an empty string for any non-Rust file |
| `hir-expand` | `println!`, `eprintln!` and `writeln!` lost the newline when their format was a raw string or a macro (`println!(concat!(…))`) |
| `hir-expand` | Additions for the service (ADR 0002): real path of a file seen under another name, and macro table rewritten only if it changes |
| `hir-def`, `hir-expand` | Also for the service: an absolute path in `#[path]` or `include!` refers to the file in the session's worktree |
| `hir-def` | Addition for `kaochbuan test`: the module that calls the tests also sees the private ones |
| `hir-ty` | A variant written through a type alias (`type A = Cow<str>; A::Borrowed("")`) made the closure lose its captures |
| `hir-ty` | An associated type inherited from the specialized implementation (`Fuse<I>` for `I: FusedIterator`) remained unknown |
| `hir-ty` | A const generic parameter passed as an argument (`_mm_slli_si128(a, 2)`) had no value |
| `hir-ty` | The hidden type of an alias `type T = impl …` defined by `#[define_opaque(T)]` remained unknown: `Backtrace`, `env::split_paths` |
| `hir-ty` | A `derive` inside an unnamed block (`const _: () = { #[derive(PartialEq)] struct … }`) produced two implementations, hence an ambiguity |
| `hir-ty` | The cache of the trait solver was shared by all crates, although each one sees other impls: `1i16 == value`, where a crate implements `PartialEq<Value> for i16`, could be taken for a comparison of two `i16` |
| `hir-ty` | A closure in a field did not take the types of its parameters from the bounds of the struct (`struct Guard<F: FnMut(&u8)> { f: F }`) |
| `hir-ty` | Trait proofs stopped at depth 50, against 128 for rustc: the `Send` proof of a large future failed |
| `hir-ty` | `PatAdjust`, which `InferenceResult::pat_adjustment` gives, was not exported |
| `hir-expand` | `line!`, `column!`, `file!` and `module_path!` gave a dummy value, `stringify!(f(x))` gave `(f (x))` in a macro, and `assert!(x)` panicked with `explicit panic` |
| `hir-expand` | `builtin/token_text.rs`: the text of `stringify!` and of `assert!` has the spaces that rustc puts, also between the tokens of a procedural macro (`v < = Self : : MAX`) |
| `hir-expand` | `include!` only read `.rs` files (ICU4X includes `*.rs.data` files) |
| `hir-expand` | Also for the service: the build script outputs copied by each worktree, and a file read by `include_str!` read again when the environment of its crate is written |
| `hir-def` | A name declared by a module, but that a `derive` gives after the others, did not take the place of the one brought by a `*`: `Condvar` of `salsa` was taken for that of `std` |
| `hir-def` | A name that `pub(crate) use m::*` brings before `pub use m::A` stayed private to its crate |
| `hir-expand` | A macro in the place of an expression could not end with `;` (`_ => fail!(e)`, for `return Err(e);`) |
| `hir-ty` | An implementation in a block was not found when only an argument of the trait is declared there (`impl Same<Key> for (u8, String)`), as `salsa` writes them |
| `hir-ty` | A constant that contains a `TypeId` had no value, nor had the array lengths computed from it |

If a rust-analyzer release fixes one of these points, delete the copy and its line in `[patch]`.
