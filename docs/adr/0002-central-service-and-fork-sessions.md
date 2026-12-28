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

Measured on 2026-12-26 with the same server, one measurement each. "Before" translates again every crate that depends on a
change, "Items" compares the items of the workspace, "Options" is the current state, with the two rules below.

| | Before | Items | Options |
|---|---|---|---|
| Functions kept, worktree 5 commits away | not measured | 96 % | 98 % |
| Functions kept, 60 commits away | not measured | 27 % | 74 % |
| Ready, 5 commits away | 33 s | 24 s | 22 to 23 s |
| Ready, 60 commits away | 37 s | 36 s | 26 to 27 s |
| Ready, same worktree | 11 to 13 s | 11 to 12 s | 11 s |
| Memory private to a session, same worktree | not measured | 2.3 GB | 2.0 GB |
| Memory private to a session, 5 commits away | 6.7 GB | 4.7 GB | 4.1 GB |
| Memory private to a session, 60 commits away | 7.7 GB | 7.8 GB | 5.8 GB |
| Memory of the base | 7.0 GB | 7.4 GB | 7.4 GB |
| First reload, 60 commits away | not measured | 3.2 s | 3.9 s |

- **An external crate that changes its features** is read with the old `cfg` and with the new one. If they only add or
  remove items, or change bodies, only the files that differ are lost, and those that write the name of an added method. If a
  type, a constant or a macro that remains is different, the crate is lost with all the external crates above it. The code of
  the workspace that uses it is translated again.
- **The names that a change reaches** are compared with the way the code writes them (alone, after `::`, as a method, as a
  macro), and only in the crates that can see them.
- **What a body defines goes away with it**: rust-analyzer makes the blocks of a modified body again, with their items.
- **The counters of passes are side by side**, away from the code that they count. Otherwise a session copies a page of the
  base for almost each function that it runs. The speed of the interpreter is the same.
- **Macros that read something** (`env!`, `include_str!`, procedural macros) are judged by their result. When a macro
  evaluated in advance contains another one, as in `concat!(env!("A"))`, its result is assumed to differ.
- **The first reload is slower**: rust-analyzer has not looked at the kept bodies yet.
- **Control.** `KAO_CHECK=1` translates again all that was kept and prints the differences in code, constants and layouts.
  It ignores padding, unions and code already optimized. No difference on the backend project, for 233,925 and 175,851
  functions, nor for 159,622 from the distant version to the recent one. The tests use it with one case per kind of dependency.
- **Accepted limit**: importing a trait of an external crate, without naming it anywhere else, can change which method a
  call reaches. The functions of that file that do not write its name are kept.

## Three worktrees at the same time

Measured on 2026-12-28 with `watch`, one measurement each, medians of 3 for the edits. Two worktrees are launched together
after the first one; one of them differs by one file.

| | ripgrep, alone | ripgrep, service | ruff, alone | ruff, service |
|---|---|---|---|---|
| First worktree ready and run | 5.3 s | 5.7 s | 17.8 s | 19.7 s |
| The two others | 5.4 s, 5.6 s | 0.7 s, 0.9 s | 20.0 s, 21.4 s | 6.6 s, 8.2 s |
| Memory of all the processes | 1.85 GB | 1.09 GB | 6.29 GB | 5.78 GB |
| Edit of `main` to the end of the run | 0.15 to 0.18 s | 0.13 to 0.15 s | 18.6 s | 2.2 to 4.6 s |

- **ruff leaves the threads of `rayon` behind.** Without the service, the program is then loaded again at each edit. With
  it, a new session replaces the old one.
- **Little memory is saved on ruff.** The cause is not known yet.

## Tests

Measured on 2026-12-28 with `test --watch` on one test of `ruff_linter`, in three identical worktrees, two rounds for each
column. The last two are launched together.

| | Alone | Service |
|---|---|---|
| First worktree, nothing loaded | 17.6 s | 22 s |
| First worktree, project already loaded | 17.6 s | 5.9 s |
| The two others | 19.1 to 20.5 s | 7.5 to 8.8 s |
| Memory of all the processes | 12.0 GB | 7.4 to 7.6 GB |
| Edit to the result of the test | 1.8 to 2.2 s | 1.6 to 2.2 s |

A single run of the 351 tests of `globset` takes 1.9 s through the service, once the project is loaded.

- **The base does not know the tests.** It has the code of the programs, without `cfg(test)`, and each session turns one
  crate into a test program. Loading the tests in the base would take one base for each target.
- **What `cfg(test)` does not touch is kept.** A file that writes it, or that calls a macro whose expansion writes it at the
  level of a module, is translated again. For the rest, only the names count, as for a modification of a worktree. An item
  that calls such a macro in its body is lost too.
- **The base prepares what the previous run of the target used**, as seen from the crate of the target: the same call can
  lead to another implementation from the crate of a program.
- **Control.** With `KAO_CHECK=1`, no difference for the 23,628 functions kept on `globset`, nor for the 45,090 on
  `ruff_linter`.

## Known limits

- `list` shows the folder from which a program was launched, not its project.
- `--native` and `--eco` are not accepted with `--service`.
- The program has no controlling terminal: it does read from and write to the terminal, but cannot open `/dev/tty`.
- A worktree shares the outputs of the base's build scripts if their inputs are identical. A script that
  reads something else, such as the commit number, will give the base's value.
- The first reload of a program launched without the service takes about 200 ms if it comes before the first cleanup,
  at least 5 s after launch. The following ones take 20 to 40 ms on ripgrep.

## Points to watch

- **Threads.** `fork` keeps only the calling thread. The base therefore has no other at that moment. The JIT and the macro
  server are restarted in the session, and rust-analyzer is compiled without its destruction threads
  (`.cargo/config.toml`).
- **Paths.** Files bear the names of those of the base. `project::real` returns the real path for positions,
  `CARGO_MANIFEST_DIR`, included files and macros.
- **C state.** A C library loaded in the base would keep its state: it must only be loaded in the session.
- **Terminal.** The client passes on its descriptors, its directory, its environment and signals.
- **Cargo.** The shared directory is locked during a build: a first compilation makes the others wait.
- **Disk space.** Only `kaochbuan clean` empties the shared cache. Each process that uses it holds a shared lock on
  `use.lock`, which the sessions inherit from their base.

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
