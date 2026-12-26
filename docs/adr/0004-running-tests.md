# ADR 0004: `kaochbuan test` hands the tests to `libtest`

- **Status:** on trial. Single runs and `--watch` are done.
- **Date:** 2026-12-26

## Decision

1. **The harness is that of Rust.** kaochbuan finds the `#[test]` functions, adds to the crate a module that lists them, as
   `rustc --test` does, and calls `libtest`. Options, output capture and messages are those of `cargo test`.
2. **One process per target**, created by `fork` once the project is loaded. `cfg(test)` is on for its crate only: cargo
   compiles a library twice for the same reason.
3. **Nothing is left out in silence.** What is not run is named, a test that reached code that cannot run never counts as a
   success, and the exit code also depends on `cargo check --tests`.
4. **With `--watch`, the process of a target never runs anything.** It keeps the translated code, follows the sources, and
   creates a new process by `fork` for each run. Nothing of a run reaches the next one: statics, threads, current directory.
   A change stops the run in progress, even if it would never have ended.
5. **A run tells what it had to translate and compile**, and the process of the target does the same work once and for all.
   Without the machine code, each run would interpret again the initialization that all the tests wait for.
6. **A change of type does not restart anything**: no value of the old type is alive, so only the code that uses it goes away.
7. **Tests that do not use what changed are not run again**, only if the process has all that the last run used.

Left to cargo: documentation tests, targets that need a compiled binary (`CARGO_BIN_EXE_…`), crates that replace `test`.

## Results of single runs

On eight public packages (semver, indexmap, bstr, itoa, serde_json, and globset, ignore and searcher of ripgrep), the 933
tests that both run give the same verdict. But loading takes 2.5 to 8 s, then `libtest` and the tests are translated: from
5 s for one test of semver to 14 s for all those of indexmap, where `cargo test` needs 0.2 and 0.5 s.

## Results of `--watch`

Time from the writing of the file to the verdict, after a change in the body of a function, on 2026-12-26. Medians of 3
measurements, except where a single one is given as such.

| | `cargo test` | `--watch` |
|---|---|---|
| ruff_linter, one test | 3.9 s | 0.65 s |
| ruff_linter, the 93 tests of `pyflakes` | 3.9 s | 2.9 s, after 4 changes that take 7.9 to 2.9 s |
| indexmap, 140 tests (single measurement) | 0.5 s with the integration tests | 0.50 s |
| ignore, 141 tests (single measurement) | 0.4 s with the integration tests | 1.2 s |

Other changes, for one test of ruff_linter (single measurements): 1.7 s for a new test or a type that changes, 0.1 to 0.9 s
to find that the test does not use the change. The start takes 15 s, and the processes hold about 2.7 GB, largely shared.

- **It pays on large packages**, where cargo spends seconds on compiling and linking, and for a few tests.
- **It does not pay on small ones**, where cargo needs less than half a second.
- **Tests that compute a lot lose part of the gain**: the code runs more slowly than that of rustc.

## Known limits

- `line!()`, `file!()`, `module_path!()`, `stringify!()` and `type_name` give the same text as rustc, on which `insta` and
  `expect-test` rely, but not in a pattern, nor `module_path!()` outside a body. A log line that contains `line!()` makes its
  function change when the code above it grows.
- Code registered before `main` (`inventory`, `ctor`) is not run: most tests of rust-analyzer fail for this reason.
- A C library with a lot of thread-local memory, such as jemalloc, can be refused by the libc. ruff_linter was measured with
  `GLIBC_TUNABLES=glibc.rtld.optional_static_tls=65536`.
- A library or a binary with `harness = false` is not run.
- A development dependency that itself uses the tested library is not seen: rust-analyzer refuses the cycle.
- The snapshots and the other files that tests read are not watched.
