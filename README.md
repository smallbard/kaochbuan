<img src="assets/logo.svg" alt="kaochbuan logo: a gull in fast flight, dragging a crab in its feet" width="160">

# kaochbuan

A development virtual machine for Rust: run a project without compiling it, and hot-reload its code on every
save. On ripgrep, a modified function body is live in 20 to 38 ms.

Status: prototype, Linux x86-64 only.

    cargo build --release
    target/release/kaochbuan run   [--bin <name>] [<project>] [-- <arguments>]
    target/release/kaochbuan watch [--bin <name>] [<project>] [-- <arguments>]
    target/release/kaochbuan list | stop

With `--service`, `run` and `watch` go through a shared service, which keeps projects in memory and shares them between
their worktrees ([ADR 0002](docs/adr/0002-central-service-and-fork-sessions.md)). It starts by itself.

`run` and `watch` give the memory used for loading back to the system a few seconds after launch.
`watch` reloads modified functions while the program is running, or runs `main` again if it has finished.

`cargo check` runs in the background at launch, then after each modification with `watch`. Its errors go to the standard
error, followed by a verdict that a script or an agent can wait for:

    src/main.rs:1:26: error[E0308]: mismatched types: expected `u32`, found `&str`
    [kaochbuan] cargo check: 1 error (see above); running this code may not work

Without errors, the line is `[kaochbuan] cargo check: ok`, with the number of warnings if there are any. `run` does not
wait for the verdict, unless the program contains code that cannot run: if it ends first, it says so. It uses the
`target` folder of the project, as `cargo check` does by hand.

C code compiled by the dependencies' `build.rs` is loaded on demand (this needs a `cc` command).

| Option | Effect |
|---|---|
| `--no-check` | Does not run `cargo check` in the background: code that rustc would reject is no longer reported |
| `--full-errors` | Shows the complete messages of rustc, with its suggestions, instead of one line for each |
| `--native a,b` | Runs the hot functions of these dependencies as optimized code; `a!` also accepts those that have global state |
| `--eco` | Limits memory use during launch, which then takes longer |
| `--quiet` | Hides loading messages, and the verdict of `cargo check` when there is no error |

| Variable | Effect |
|---|---|
| `KAO_CACHE` | Directory of the cache shared by all projects, by default `~/.cache/kaochbuan` |
| `KAO_SERVICE=1` | Same as `--service` |
| `KAO_IDLE` | Seconds after which the service stops a project that no longer runs, by default 1800 |
| `KAO_THREADS` | Number of threads used to prepare a program |
| `KAO_BRIDGE_LOG=1` | Says which functions `--native` runs as optimized code, and why the others stay interpreted |

- [`docs/adr/`](docs/adr/): architecture decisions
- [`bench/`](bench/): speed measurements and correctness test

Before a commit, as the CI checks:

    cargo fmt && cargo fmt --manifest-path bench/conformance/Cargo.toml
    cargo clippy --all-targets -- -D warnings

The rules are in `rustfmt.toml` and in the `lints` sections of `Cargo.toml`.
