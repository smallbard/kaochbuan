# ADR 0004: `kaochbuan test` hands the tests to `libtest`

- **Status:** on trial. Single runs and `--watch` are done, for a package or a workspace.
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
8. **The tests of two targets never run at the same time**, as with cargo: they can share a port or a file. But the targets
   that wait for their turn translate their code meanwhile, in at most 8 processes, fewer if memory is short.
9. **What all targets use is translated once**, before the first `fork`: `libtest` and the start of a program. Each target
   also notes in the cache what its run needed, so that the next one prepares it.
10. **What a program registers before `main` runs**, as the crates `inventory` and `ctor` do with statics of the section
   `.init_array`. Nothing lists them: kaochbuan starts from the crates whose text names this section, and searches those that
   depend on them, in modules, unnamed constants, and the functions whose text can hide one.
11. **The stack that the program sees is that of its frames.** `stacker` asks native functions how much stack remains, and
   continues on another one. Those of the host say nothing of interpreted calls: kaochbuan answers in their place, and gives
   a new stack at each change.
12. **`cfg(debug_assertions)` is that of cargo**, for each crate, in `run` as in `test`. It is on, unless a profile speaks of
    it: cargo is then asked for its unit graph, which only nightly versions give without `RUSTC_BOOTSTRAP`. The standard
    library is read without it, as rustc delivers it.

Left to cargo: documentation tests, targets that need a compiled binary (`CARGO_BIN_EXE_…`, `cargo_bin`), crates that replace `test`.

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

On 2026-12-28, for `ruff_linter`, medians of 5 changes: 1.9 s for one snapshot test, 2.8 s for the 93 tests of
`pyflakes`, and 4 to 6 s with cargo. The test of the table above does almost nothing; this one spends 1.3 s running.

- **What runs before `main` was looked for in the whole project after each change**, which took 0.7 s. salsa now keeps the
  result for each function: a reload went from 1.0 to 0.2 s.
- **It pays on large packages**, where cargo spends seconds on compiling and linking, and for a few tests.
- **It does not pay on small ones**, where cargo needs less than half a second.
- **Tests that compute a lot lose part of the gain**: the code runs more slowly than that of rustc.

## Results on workspaces

On 2026-12-27, all targets, single measurements unless stated otherwise:

| | `cargo test --tests` | kaochbuan |
|---|---|---|
| ripgrep, single run: 13 targets, 980 tests | 3 s once built | 18 s, 45 s before points 8 and 9 |
| ripgrep, change in `globset`, median of 3 | 2.2 s | 0.92 s with `--watch` |
| ruff, single run: 67 targets, 10,153 tests | 32 s once built | 11 min 30 s, while other tests ran |

- On ripgrep, the 980 tests give the same verdict. With `--watch`, five errors put in turn in four crates make the same
  tests fail as with cargo, up to 140 of them, and each time only 1 to 5 targets run again.
- On ruff, on 2026-12-28, 9,508 tests pass with 4 at the same time in the two language servers, and 1 fails, because
  it exceeds a delay (see below). 645 tests need a compiled binary. The time in the table was measured before point
  11, when two targets exhausted the stack, and before point 12.
- Before point 10, more than 2,700 tests of ruff failed, as `salsa` could not register its tables.
- `--watch` keeps a process for each target: 5.7 GB for ripgrep. It refuses to start if memory would be short.

## Known limits

- `line!()`, `file!()`, `module_path!()`, `stringify!()` and `type_name` give the same text as rustc, on which `insta` and
  `expect-test` rely, but not in a pattern, nor `module_path!()` outside a body. A log line that contains `line!()` makes its
  function change when the code above it grows.
- What runs before `main` is only looked for on Linux's `.init_array`, and not in a function whose text gives no hint of it.
- `stringify!` and `assert!` do not go to a new line after 78 columns, as rustc does. In what a `macro_rules!` gives to a
  procedural macro, `a::<u8>` becomes `a :: < u8 >` instead of `a ::< u8 >`.
- `type_name` writes the lifetimes, `Program<'_>`, as rustc does since 1.91, even with an older toolchain.
- A C library with a lot of thread-local memory, such as jemalloc, can be refused by the libc. ruff_linter was measured with
  `GLIBC_TUNABLES=glibc.rtld.optional_static_tls=65536`.
- A library or a binary with `harness = false` is not run.
- A development dependency that itself uses the tested library is not seen: rust-analyzer refuses the cycle.
- The profile is always `dev`: a setting written only for `[profile.test]` is not seen. `overflow-checks = false` is ignored.
- The first run is slow enough to exceed the delays that some tests give themselves, such as 10 s for the answer of a server.
  In `ty_server`, about 30 tests fail for this reason or as a consequence, 1 to 5 with `--test-threads=4`, and none of these
  one at a time.
- The snapshots and the other files that tests read are not watched.
