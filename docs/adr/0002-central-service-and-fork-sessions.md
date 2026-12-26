# ADR 0002: a central service and sessions created by `fork`

- **Status:** accepted, on trial behind `--service`. Steps 1 and 3 done, steps 2 and 4 partly done.
- **Date:** 2026-12-24

## Context

Target usage: 2 or 3 projects open at the same time, with 4 or 5 worktrees for the largest ones, i.e. 8 to 15 programs.
Today, each one requires a complete kaochbuan process, which reloads and reanalyzes `std` and the dependencies.
A "hello world" takes about 550 MB, ripgrep 1,060 MB.

What the projects really share, observed on a large backend project and its neighbours:

- **Between worktrees of one project:** four different `Cargo.lock` files for five worktrees of the backend project, but all the
  external dependencies of the other worktrees (833 to 847) are present in `main`.
- **Source differences:** one worktree is identical to `main`, three are 400 to 560 commits behind with about a thousand
  different files.
- **Between projects:** 27 to 89% of the packages of the smaller one have the same version in the other. Features reduce
  this sharing further: after the backend project, ripgrep finds only 29 crates out of 85, mostly those of `std`.

## Decision

1. **One service per user** keeps *bases* in memory: rust-analyzer, IL and machine code, all ready.
2. **One process per program**, called a *session*, created by `fork` from a base. Memory is shared until it is first
   modified, and the machine code remains valid because addresses do not change.
3. **The session adapts to its worktree after the `fork`.** Its files take the identity of those of the base, and only
   the differences are reloaded:
   - *as a modification*, if the manifests and the Cargo configuration are the same;
   - *by graph change* otherwise: Cargo is queried, and only the affected crates are retranslated;
   - *reloaded*, if a file read by `include_str!` differs: the project then keeps its own file names.
4. **The base never runs the program.** It prepares itself by translating and compiling the functions that
   previous sessions used.
5. **A shared disk cache**, `~/.cache/kaochbuan`, serves all projects.

```mermaid
flowchart TB
    CLI[kaochbuan run / watch, editor, agent] -->|Unix socket| S[Service]
    S --> B1[Base project 1]
    S --> B2[Base project 2]
    B1 -->|fork| W1[Session worktree 1]
    B1 -->|fork| W2[Session worktree 2]
    B2 -->|fork| W3[Session]
    W1 -.->|functions used| B1
    B1 & B2 --- D[(Shared disk cache)]
```

## What was rejected

| Option | Reason |
|---|---|
| A single VM for all programs | Current directory, environment, signals, `exit` and C state belong to the process; a segfault would stop everything |
| One rust-analyzer for all and lightweight executors | Shares more, but requires code that can be moved between processes, and one modification blocks the other projects. To be reconsidered if `fork` is not enough |
| One base per identical `Cargo.lock` | Almost every worktree would have its own |

## Results of step 1

Measurements from 2026-12-24 on ripgrep, on a loaded machine: memory figures are reliable, durations are orders of
magnitude. "Private" is the memory the session does not share.

| Situation | Private memory after launch | After 50 reloads |
|---|---|---|
| Independent process, before this step | 1,060 MB | not measured |
| Independent process, after cleanup | about 730 MB | not measured |
| Session on the same worktree | 48 MB | 265 MB |
| Session *as a modification* (5 files, 13 functions) | 270 MB | 330 MB |
| Session *by graph change* | 526 MB | 575 MB |

- **Sharing erodes in a step, not along a slope.** The first reload copied 220 MB, because salsa
  then forgets its surplus results. Doing this cleanup in the base before the `fork` brings this cost down to 75 MB. Memory
  still grows by about 90 MB over the next 10 reloads, then hardly at all.
- **The cleanup also benefits `watch` alone**: one third less memory, 5 s after launch.
- **`OUT_DIR` prevented sharing**: each worktree had its own, so 23 more dependencies seemed
  different. With a shared build directory, all the external dependencies of ripgrep are kept.
- **Five ripgrep worktrees** would take about 2.4 GB, against 5.3 GB before this step and 3.7 GB with the
  cleanup alone. This is an estimate: one base of 710 MB and five sessions of 330 MB.
- **A large backend project loads**: 951 crates, 445 MB before any execution. The first time, 43 s, of which 39 s to compile
  its build scripts and macros; then 21 s, but on a saturated machine. Its execution was not
  measured.

## Results of step 3

Private memory of a session after one run, measured on 2026-12-24. The base is added once.

| | Without service | Base | Same worktree | Close worktree | Worktree 400 to 560 commits behind |
|---|---|---|---|---|---|
| ripgrep, memory | 730 MB | 698 MB | 159 to 184 MB | 215 MB | |
| ripgrep, ready then run | about 3 s | | 0.45 s | 0.6 s | |
| Backend project, memory | 1,720 MB | 1,712 MB | 88 to 238 MB | 235 MB | 1,150 to 1,190 MB |
| Backend project, ready then run | 17 s | | less than 1 s | 6 s | 8 to 10 s |

The main binary of the backend project has been running since the VM started accepting `async` (ADR 0003). Its measurements are below.

The five real worktrees of the backend project take 5.7 GB instead of about 8.6 GB. The latter
value is estimated from a single measured process. With five worktrees close to `main`, it would be about 2.7 GB.

The planned stopping point is therefore passed, clearly for close worktrees, and by only a third for old ones:
when a shared dependency changes options there, rust-analyzer rechecks everything that follows from it.

What these measurements taught us:

- **`malloc` destroys sharing.** It fills the holes in the base's memory, and each small block causes a page to be
  copied. A session therefore has its own allocator (`crates/cli/src/memory.rs`), and never frees inherited blocks.
- **Prepare only what is useful.** Everything reachable from `main` amounts to 188,000 functions and 4.5 GB on
  the backend project. Sessions therefore record the functions they use, and the base translates only those.
- **The base rehearses a reload** before the first `fork`, so that its tables are already filled.
- **A dependency is declared stable** to rust-analyzer. Otherwise, any graph change causes it to be rechecked.

## Parallel first launch

Measured on 2026-12-25 with the backend project, 16 cores. "Before": `main` at commit `4acc132`.

| | Before | After |
|---|---|---|
| Without service | 35.8 s | 12.8 s |
| First launch with service | not measured on a quiet machine | 15 s |
| Subsequent launches, same worktree | 1 s | 1.1 s |
| Worktree 5 commits away | 16 s | 8 to 11 s |
| Worktree several hundred commits behind | 26 to 28 s | 9 to 12 s |

- **Two thirds of the time** went into resolving the names of 812 crates, one after the other. `names::resolve` does it on
  at most 8 threads, in dependency order and longest chain first. Beyond 8, nothing changes: that
  chain needs 7 s of computation. Trait `impl`s and source patching are also processed in parallel.
- **One macro server per thread**: each answers only one request at a time. A crate always keeps the same one, because
  a macro may remember its previous calls. Eight servers take about 120 MB.
- **A session resolved the local crates twice**: the environment of the moved crates was fixed after the fact.
- **Memory.** A session of this binary takes 1.5 GB for a worktree 5 commits away, and 2.7 GB for an old one; the base,
  2.7 GB. The number of threads hardly changes this: 1.4 GB with a single one.

`KAO_THREADS` sets the number of threads.

## A real server

Measured on 2026-12-26: the web server of the backend project (PostgreSQL, background jobs), in `watch` mode with
`--service`. Single measurements, except for reloads.

| | Result |
|---|---|
| Ready without the service | 50 s |
| Ready, first worktree of the service | 52 s |
| Ready, worktree 5 or 60 commits away | 42 s, 41 s |
| Modified page visible, server running (5 tries in each of 2 worktrees) | 1.6 to 1.9 s, 2.4 s the first time |
| Memory private to each session | 7 to 8 GB |
| Memory of the base | 3.1 GB |

- **In a reload**, translation takes 1 ms, rereading and comparing sources 0.6 s. The remaining second is not explained
  yet.

## Complete preparation

Measured on 2026-12-26 with the same server, one or two measurements each. "Before" is the table above.

| | Before | After |
|---|---|---|
| Functions prepared by the base | 15 % | 99.8 % |
| Ready, same worktree, prepared base | not measured | 12 s |
| Ready, worktree 5 commits away | 42 s | 32 to 34 s |
| Memory private to a session, same worktree | about 7 GB | 2.1 to 2.7 GB |
| Memory private to a session, 5 commits away | 7.1 GB | 6.0 to 6.8 GB |
| Memory of the base | 3.1 GB | 6.7 GB |
| First reload, then the next ones | 2.4 s, 1.6 to 1.9 s | 3.5 s, 1.7 to 2.1 s |

The base needs about one minute, after its first program, to be ready.

- **Calls through a `dyn Trait`** were the cause: their target depends on the value. The base notes which types become
  which `dyn`, and which methods are called on it, then prepares the combinations already used.
- **The profile includes the generic parameters.** Without them, the base translated every instance of a function in use:
  three times too many, for 9 GB.
- **Generated code belongs to a worktree.** Cargo gives the same output folder to the build scripts of all the worktrees,
  and only compares dates: a worktree could run with the generated code, or the macros, of another one. Each one now
  copies its outputs to `out/` in the cache, and what was built for another one is built again (`project::Turn`).
- **An included file** (`include_str!`) that differs is a modification of the crates that include it. Before, the session
  reloaded everything, and the base started over.
- **Not solved at this step**: a worktree whose crates at the bottom of the graph differ translates again everything that
  mentions the workspace. The next section deals with it.

## Keeping what a change does not concern

The base notes what each translated function depends on: signatures, bodies, types, traits, constants and macros. When a
session changes version, it compares the text of these items, without asking rust-analyzer. Asking it was tried: about
10 s, and 3.5 to 3.9 GB of copied pages.

Measured on 2026-12-26 with the same server, one measurement each, on the same day for both columns.

| | Before | After |
|---|---|---|
| Functions kept, worktree 5 commits away | not measured | 96 % |
| Functions kept, 60 commits away | not measured | 27 % |
| Ready, 5 commits away | 33 s | 24 s |
| Ready, 60 commits away | 37 s | 36 s |
| Ready, same worktree | 11 to 13 s | 11 to 12 s |
| Memory private to a session, 5 commits away | 6.7 GB | 4.8 GB |
| Memory private to a session, 60 commits away | 7.7 GB | 7.8 GB |
| Memory of the base | 7.0 GB | 7.3 GB |
| First reload after a change of version | 2.1 s | 3.1 s |

- **Nothing is gained when an external crate changes its features.** This is the case 60 commits away: everything above
  such a crate is translated again. Only its text is known to be the same, not what `cfg` keeps of it.
- **Macros that read something** (`env!`, `include_str!`, procedural macros) are judged by their result. When a macro
  evaluated in advance contains another one, as in `concat!(env!("A"))`, its result is assumed to differ.
- **The first reload is slower**: rust-analyzer has not looked at the kept bodies yet.
- **Control.** `KAO_CHECK=1` translates again all that was kept and prints the differences in code, constants and layouts.
  It ignores padding, unions and code already optimized. No difference on the backend project, for 228,232 and 64,704
  functions. The tests use it with one case per kind of dependency.
- **Accepted limit**: importing a trait of an external crate, without naming it anywhere else, can change which method a
  call reaches. The functions of that file that do not write its name are kept.

## Known limits

- `--native` and `--eco` are not accepted with `--service`.
- The program has no controlling terminal: it does read from and write to the terminal, but cannot open `/dev/tty`.
- A worktree shares the outputs of the base's build scripts if their inputs are identical. A script that
  reads something else, such as the commit number, will give the base's value.
- The first reload of a program launched without the service takes about 200 ms if it comes before the first cleanup,
  at least 5 s after launch. The following ones take 20 to 40 ms on ripgrep.
- A reload does not see that an array length changed if it comes from a constant that the type only names, such as
  `[u8; <T as Trait>::LEN]`: the old size remains until the program is restarted.

## Points to watch

- **Threads.** `fork` keeps only the calling thread. The base therefore has no other at that moment. The JIT and the macro
  server are restarted in the session, and rust-analyzer is compiled without its destruction threads
  (`.cargo/config.toml`).
- **Paths.** Files bear the names of those of the base. `project::real` returns the real path for positions,
  `CARGO_MANIFEST_DIR`, included files and macros.
- **C state.** A C library loaded in the base would keep its state: it must only be loaded in the session.
- **Terminal.** The client passes on its descriptors, its directory, its environment and signals.
- **Cargo.** The shared directory is locked during a build: a first compilation makes the others wait.
- **Disk space.** Nothing empties the shared cache yet.

## Steps

1. **Feasibility**: done, see above. The `project::Front` loader and `Machine::switch` came out of it.
2. **Shared disk cache**: done for build scripts, macros and C libraries. The `--native` bridges
   and the cleanup remain.
3. **Service and sessions**: done. `run` and `watch` accept `--service` (or `KAO_SERVICE=1`), `list` and `stop` control
   the service. A base without a program stops after 30 minutes (`KAO_IDLE`, in
   seconds).
4. **Preparing the bases**: parallel translation and analysis are done. Machine code prepared
   in advance and `cargo check` taking turns remain.
5. **API** for editors and agents: launch, stop, list, read errors, follow reloads.

The service will become the default mode once it has been used for some time on real projects.
