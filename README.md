<p align="center">
  <img src="assets/logo.svg" alt="kaochbuan logo: a gull in fast flight, dragging a crab in its feet" width="220">
</p>

<h1 align="center">kaochbuan</h1>

<p align="center">
  <strong>A development virtual machine for Rust.</strong><br>
  Run a project without compiling it, and hot-reload its code on every save.
</p>

<p align="center">
  <a href="https://github.com/smallbard/kaochbuan/actions/workflows/ci.yml"><img src="https://github.com/smallbard/kaochbuan/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
</p>

<p align="center">
  <a href="#quick-start">Quick start</a> ·
  <a href="#hot-reload">Hot reload</a> ·
  <a href="#usage">Usage</a> ·
  <a href="#performance">Performance</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="#limits">Limits</a> ·
  <a href="#contributing">Contributing</a>
</p>

---

kaochbuan runs the code of a Cargo project, its dependencies and `std` in a virtual machine, straight from their
sources. When you save a file, it replaces the modified functions in the running program, which keeps its state. On
ripgrep, a modified function body is live in 20 to 38 ms.

**The price is execution speed.** Once hot, code takes about 3 times as long as in a release build on small programs, and
over 30 times on a ripgrep search. The first run of any code is slower still, and the program uses more memory. See
[Performance](#performance).

- **No changes to your code**: no macro, no attribute, no special entry point.
- **Real programs**: threads, `async`, procedural macros, build scripts, `unsafe` and C dependencies.
- **rustc still has the last word**: `cargo check` runs in the background and reports its errors.
- **Made for several worktrees**: an optional service keeps projects in memory and shares them between programs.

> [!WARNING]
> kaochbuan is a prototype, for Linux x86-64 only. It is a development tool: keep building what you ship with `cargo`.

## Quick start

You need Linux x86-64, [rustup](https://rustup.rs) and, if your dependencies contain C code, a `cc` command.

    git clone https://github.com/smallbard/kaochbuan
    cd kaochbuan
    cargo install --locked --path crates/cli

rustup installs the pinned toolchain by itself. Then, in any Cargo project that has a binary:

    kaochbuan watch

For example, with this program:

```rust
use std::{thread::sleep, time::Duration};

fn greeting(n: u32) -> String {
    format!("Hello #{n}")
}

fn main() {
    for n in 1.. {
        println!("{}", greeting(n));
        sleep(Duration::from_secs(1));
    }
}
```

replace `Hello` with `Bonjour` and save. The loop goes on, and the counter keeps its value:

```text
[kaochbuan] project loaded in 2.1s
[kaochbuan] cargo check: ok
Hello #1
...
Hello #10
[kaochbuan] reloaded in 8.4ms (sources 1.0ms, comparison 1.8ms, translation 57.3µs): greeting
Bonjour #11
[kaochbuan] cargo check: ok
Bonjour #12
```

**Rust version:** kaochbuan is tested with Rust 1.101 only. It reads the standard library of the toolchain that your
project uses, and may fail with another version. If this toolchain lacks the `rust-src` component, it is added through
rustup.

## Hot reload

`watch` applies modifications while the program is running, or runs `main` again if it has finished. Calls already in
progress finish on the old code; the next ones use the new code.

| Change | Effect |
|---|---|
| Function body | Replaced |
| Signature | Replaced together with all its callers |
| Function added, renamed or deleted, new file | Taken into account |
| Syntax error, such as a missing brace | Nothing is applied: the previous version keeps running, and the error is displayed |
| Function that kaochbuan cannot translate, such as one with a type error | Replaced, but panics with the error if it is called; the rest keeps running |
| Error that only rustc sees, such as a borrow error | The new code runs, and `cargo check` reports the error |
| Closure or future that already exists | Keeps the old code |
| Initial value of a `static` | Ignored until restart, with a warning |
| Fields or variants of a type | The program restarts |
| `Cargo.toml`, `build.rs`, C file, file read by `include_str!` or `include_bytes!` | The program restarts |

A task that has been running since startup, such as the loop of a server, therefore keeps the old code of the `async`
functions that it awaits directly.

## Usage

    kaochbuan run   [options] [<project>] [-- <arguments>]
    kaochbuan watch [options] [<project>] [-- <arguments>]
    kaochbuan test  [--watch] [--service] [--workspace | -p <package>] [<filter>] [-- <options of libtest>]
    kaochbuan list | stop | clean

`<project>` is the current directory by default. `list` shows what the service keeps in memory, and `stop` stops it.
`clean` empties the cache that all projects share, unless a program or the service is using it: the next launch of each
project then builds its macros and build scripts again.

| Option | Effect |
|---|---|
| `--bin <name>` | Chooses the binary, if the project has several |
| `--service` | Goes through the shared service, see below |
| `--no-check` | Does not run `cargo check` in the background: code that rustc would reject is no longer reported |
| `--full-errors` | Shows the complete messages of rustc, with its suggestions, instead of one line for each |
| `--native <dependencies>` | Runs hot functions of these dependencies as optimized native code, see below |
| `--eco` | Limits memory use during launch, which then takes longer |
| `--quiet` | Hides loading messages, and the verdict of `cargo check` when there is no error |

| Variable | Effect |
|---|---|
| `KAO_CACHE` | Directory of the cache shared by all projects, by default `~/.cache/kaochbuan` |
| `KAO_SERVICE=1` | Same as `--service` |
| `KAO_IDLE` | Seconds after which the service stops a project that no longer runs, by default 1800 |
| `KAO_THREADS` | Number of threads used to prepare a program |
| `KAO_BRIDGE_LOG=1` | Says which functions `--native` runs as optimized code, and why the others stay interpreted |

The variables used to debug kaochbuan itself are in [`bench/README.md`](bench/README.md).

### Tests

`kaochbuan test` runs the unit and integration tests of the package in the current directory, with the options and the output
of `cargo test`. `--workspace`, `--exclude` and `-p` choose the packages as they do for cargo. It names what it leaves to
cargo, such as documentation tests.

With `--watch`, it stays there and runs them again after each modification, except the targets that do not use what changed.
This is where time is saved, on large packages and workspaces: a single run is slower than `cargo test`.
The command is on trial: see [ADR 0004](docs/adr/0004-running-tests.md) for the measurements and the limits.

### Errors of rustc

`cargo check` runs in the background at launch, then after each modification with `watch`. Its errors go to the standard
error, followed by a verdict that a script or an agent can wait for:

```text
src/main.rs:4:5: error[E0308]: mismatched types: expected `String`, found `u32`
[kaochbuan] cargo check: 1 error (see above); running this code may not work
```

Without errors, the line is `[kaochbuan] cargo check: ok`, with the number of warnings if there are any. `run` does not
wait for the verdict, unless the program contains code that cannot run: if it ends first, it says so. The check uses the
`target` folder of the project, as `cargo check` does by hand.

Until the verdict, kaochbuan may run code that the borrow checker rejects, whose behaviour is then undefined.

### Native dependencies

`--native` takes direct dependencies of the project, separated by commas. Their hot functions are compiled by rustc in
release mode, in the background, then reused by later runs. Until then, they are interpreted or go through the JIT, like
the rest of the program.

    KAO_BRIDGE_LOG=1 kaochbuan run --native <dependency>,<dependency>

This option is experimental, and often brings nothing: many functions are refused, such as those that are private, that
use a private type or that are generic over a type of your project. `KAO_BRIDGE_LOG=1` says which ones are accepted, and
why the others are not. Measure before you keep it.

Functions that use a mutable `static` or a `thread_local` are refused too, because native code would have its own copy.
If this is harmless for a dependency, add `!` after its name to accept them; most shells need quotes: `--native 'name!'`.

### Shared service

With `--service`, `run`, `watch` and `test` ask a service, started on demand, for a program that is already loaded and
analyzed. Launching ripgrep again from the same worktree then takes 0.45 s instead of about 3 s, and its worktrees share
most of their memory. With `test --watch` in three worktrees of ruff, the second and the third are ready in 8 to 9 s
instead of 19 to 21 s, except the very first time. This mode is on trial, and does not accept `--native` or `--eco`. See
[ADR 0002](docs/adr/0002-central-service-and-fork-sessions.md).

## Performance

ripgrep on an idle 16-thread machine, compared with [Subsecond](https://docs.rs/subsecond/0.7.10/subsecond/), the
hot-patching tool of Dioxus. Each reload is the median of 10 modifications of a constant, from the write of the file to
the first run of the new code.

| ripgrep | kaochbuan | Subsecond |
|---|---|---|
| Modification in `main.rs` | **22 ms** | 428 ms |
| Modification in the `searcher` crate | **17 ms** | 798 ms |
| Very first reload | **51 ms** | 426 ms |
| One search, once the code is hot (native release: 2.3 ms) | 77 ms | **12 ms** |
| Very first search | 1,794 ms | **14 ms** |
| Memory, tool and program | 656 MB | **225 MB** |

kaochbuan trades memory, the first launch and some execution speed for fast reloads.

- **Execution speed:** on 14 small programs, the geometric mean is 0.5 times the duration of a native debug build, and
  3 times that of a release build. Text processing and floating-point matrices are the weak points: 12 and 22 times
  release.
- **Large projects:** on the web server of a backend project, a modified page is visible in 1.6 to 1.9 s, and the server
  is ready in 50 s without the service.

The method, the limits of this comparison and the commands to reproduce it are in [`bench/README.md`](bench/README.md).

## How it works

```mermaid
flowchart LR
    F[Modified file] --> RA[rust-analyzer, kept in memory]
    F --> CC[cargo check in the background]
    RA --> IL[Dedicated IL]
    IL --> B[Bytecode and optimizer]
    B --> I[Interpreter]
    B --> J[Cranelift JIT, for hot functions]
```

1. **rust-analyzer** parses the code, expands macros and finds the types. It stays in memory, so that a modification
   costs only what it changes.
2. **kaochbuan translates each function** to its own intermediate language, where drops, bounds checks and the cleanup
   after a panic are explicit.
3. **The interpreter runs it**, then the optimizer and a JIT based on Cranelift take over the hot functions.
4. **Calls go through a table of functions**: a reload replaces its entries, between two steps of the program.

The decisions, with the alternatives that were rejected and the measurements, are in [`docs/adr/`](docs/adr/):

- [ADR 0001](docs/adr/0001-dedicated-il-from-rust-analyzer.md): a dedicated IL, produced from rust-analyzer
- [ADR 0002](docs/adr/0002-central-service-and-fork-sessions.md): a central service and sessions created by `fork`
- [ADR 0003](docs/adr/0003-async-as-a-state-machine-in-the-il.md): `async` becomes a state machine in the IL
- [ADR 0004](docs/adr/0004-running-tests.md): `kaochbuan test` hands the tests to `libtest`

## Limits

- Linux x86-64 only.
- `asm!` is accepted only without instructions, and unstable generators are rejected.
- `#[global_allocator]` and the link options of build scripts (`rustc-link-arg`) are ignored.
- Processors are seen as limited to SSE2.
- All atomic operations use the strictest ordering: one that is too weak in your code may go unnoticed.
- The size of a future differs from the one that rustc gives.
- An `impl` written in a function for a type or a trait of another crate, such as `impl PartialEq<Local> for u8`, is not seen:
  using it is an error.
- The shared cache only grows: `kaochbuan clean` empties it.

The ADRs give the complete lists.

## Contributing

| Folder | Content |
|---|---|
| [`crates/kaochbuan`](crates/kaochbuan/) | The virtual machine: translation, optimizer, interpreter, JIT, reload |
| [`crates/cli`](crates/cli/) | The `kaochbuan` command, the service and the integration tests |
| [`bench`](bench/) | Speed measurements, and a corpus of cases compared with native execution |
| [`vendor`](vendor/) | Copies of three rust-analyzer crates, with [our fixes](vendor/README.md) |
| [`docs/adr`](docs/adr/) | Architecture decisions |

Before a commit, as the CI checks:

    cargo fmt && cargo fmt --manifest-path bench/conformance/Cargo.toml
    cargo clippy --release --all-targets -- -D warnings
    cargo test --release --workspace

The rules are in `rustfmt.toml` and in the `lints` sections of `Cargo.toml`. If you find a program that behaves
differently than with `cargo run`, a small example that reproduces it is the most useful report.

## License

kaochbuan is distributed under either the [Apache License 2.0](LICENSE-APACHE) or the [MIT license](LICENSE-MIT), at your
option. The crates in `vendor/` come from [rust-analyzer](https://github.com/rust-lang/rust-analyzer), under the same
two licenses.

Unless you explicitly state otherwise, any contribution that you intentionally submit for inclusion in kaochbuan, as
defined in the Apache License 2.0, is dual licensed as above, without any additional terms or conditions.
