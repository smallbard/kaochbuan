# ADR 0004: `kaochbuan test` hands the tests to `libtest`

- **Status:** on trial. Step 1 done; its results decide whether the others follow.
- **Date:** 2026-12-26

## Decision

1. **The harness is that of Rust.** kaochbuan finds the `#[test]` functions, adds to the crate a module that lists them, as
   `rustc --test` does, and calls `libtest`. Options, output capture and messages are those of `cargo test`.
2. **One process per target**, created by `fork` once the project is loaded. `cfg(test)` is on for its crate only: cargo
   compiles a library twice for the same reason.
3. **Nothing is left out in silence.** What is not run is named, a test that reached code that cannot run never counts as a
   success, and the exit code also depends on `cargo check --tests`.

Left to cargo: documentation tests, targets that need a compiled binary (`CARGO_BIN_EXE_…`), crates that replace `test`.

## Results of step 1

On eight public packages (semver, indexmap, bstr, itoa, serde_json, and globset, ignore and searcher of ripgrep), the 933
tests that both run give the same verdict.

Time after a modification, medians of 2 or 3 measurements on 2026-12-26. "Again" runs the tests a second time in a machine
that stays loaded: it is what a `--watch` would cost, without the reload itself.

| | `cargo test` | `kaochbuan test` | Again |
|---|---|---|---|
| semver, one test | 0.2 s | 5.0 s | 0.02 to 0.07 s |
| serde_json, `--test test` | not measured | not measured | 0.09 to 0.25 s, one test fails |
| indexmap, library and integration tests | 0.5 s | 14.1 s | 0.05 to 0.11 s, library only |
| ignore, library and integration tests | 0.4 s | 12.5 s | 0.10 to 0.21 s, library only |
| `hir-ty` of rust-analyzer, almost no test | 2.1 s | 11.6 s | less than 0.04 s |

- **A single run loses everywhere**: loading takes 2.5 to 8 s, then the first run translates `libtest` and the tests.
- **Only a machine that stays loaded can win**, and mostly on large packages, where cargo needs seconds.

## Known limits

- `syntax`, of rust-analyzer, does not run: `as_ptr` on an `unsafe fn` pointer is missing.
- The tests of nushell, which have their own harness, made the machine panic endlessly. Cause not found.
- A development dependency that itself uses the tested library is not seen: rust-analyzer refuses the cycle.
