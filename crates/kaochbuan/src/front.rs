//! The project as rust-analyzer sees it: loading, touch-ups of the sources, names, macros, items of the standard library.
pub mod cache;
pub mod compare;
pub mod find;
pub mod harness;
pub mod macros;
pub mod names;
pub mod profile;
pub mod project;
pub mod texts;
pub mod touchups;
pub mod type_name;
