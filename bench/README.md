# rust-vm-bench

Measures the "file modified → MIR up to date" delay with rust-analyzer (tag 2026-12-21), and compares it
with incremental cargo on the same modifications. Work on a **copy** of the project: the sources
are modified then restored (but not if the process is killed). Run the commands one at a time, on an idle machine.

    cargo build --release                      # from the repository root or bench/
    cd bench; X=../target/release/rust-vm-bench
    $X ra    <project> scenarios/ripgrep.json 10          # --deps: adds the MIR of the dependencies and std (~1 min)
    $X cargo <project> scenarios/ripgrep.json 10 /tmp/t-check check
    $X cargo <project> scenarios/ripgrep.json 10 /tmp/t-build build

A scenario = a file, a unique anchor after which to insert code, and the expected function.

Limits: a MIR that is produced is not necessarily identical to rustc's; monomorphization, IL
generation and file-watching latency are not measured.

## Interpreter speed

    $X speed conformance          # CPU time of the VM, compared with native debug and release (~1 min)
    $X speed conformance arith --il

The programs are in `conformance/src/speed.rs`. "jit" = functions compiled to machine code.

## Comparison with Subsecond

[Subsecond](https://docs.rs/subsecond/0.7.10/subsecond/) is the hot-patching tool of Dioxus: it compiles the modified
crate with rustc, then links the result into the running program.

    git clone --depth 1 --branch 15.1.0 https://github.com/BurntSushi/ripgrep /tmp/ripgrep
    python3 subsecond/compare.py /tmp/ripgrep /tmp/compare <path of dx>     # ~1 min, needs the Dioxus CLI

The delay goes from the write of the file to the first run of the new code. Measured on 2026-12-27 with `dx` 0.7.12 and
Rust 1.101, on an idle 16-thread machine, after 30 searches in ripgrep's own `crates` folder. Each reload is the median
of 10 modifications, and each figure the median of three runs.

| ripgrep | kaochbuan | Subsecond |
|---|---|---|
| Modification in `main.rs` | **22 ms** | 428 ms |
| Modification in the `searcher` crate | **17 ms** | 798 ms |
| Very first reload | **51 ms** | 426 ms |
| One search, once the code is hot (native release: 2.3 ms) | **10 ms** | 12 ms |
| Very first search | 1,794 ms | **14 ms** |
| Memory, tool and program | 656 MB | **225 MB** |

- **Best case for both:** the modification changes one constant in a small function. Renames, type changes and large
  projects were not compared.
- **Search spends most of its time in vectors**, which the VM compiles since 2026-12-31: that row was measured again on
  that day for kaochbuan only, on a machine shared with other programs. It took 77 ms before. Do not generalize the
  comparison with Subsecond, which runs native debug code. See the table of [ADR 0001](../docs/adr/0001-dedicated-il-from-rust-analyzer.md).
- **Variations:** over the three runs, the memory of kaochbuan went from 649 to 661 MB, and its very first search from 1,661
  to 1,911 ms.
- **Inner crates:** the documentation of Subsecond 0.7.10 says that only the crate of `main.rs` is patched. `dx` 0.7.12
  does patch `searcher`, by also recompiling the crates between it and `main.rs`.
- **Beyond speed:** Subsecond needs calls to `subsecond::call` in the program, but supports many more platforms.

## Correctness test

    $X exact conformance                 # the whole corpus (256 cases) on the kaochbuan VM
    $X exact conformance drops:: --il    # filter by name, with our IL
    $X exact conformance drops:: --ra    # rust-analyzer's MIR interpreter; --mir prints its MIR
    KAO_TRACE=1 $X exact conformance drops::boxed_dyn   # call trace on stderr

`conformance/` contains cases that return a trace (values, drop order). Each case is run
natively, then by the VM. "DIVERGENT" = wrong result without an error;
"failure" = no result. A divergence can come from the translation **or** from the interpreter: read the IL to decide.

Each case also goes through a machine that optimizes and compiles everything from the second call on.

    $X scan conformance                  # macros that rust-analyzer does not resolve, in the whole crate graph
    $X types <project> [crate]           # expressions of local code whose type rust-analyzer does not find

Useful variables, also for `kaochbuan`:

| Variable | Effect |
|---|---|
| `KAO_NO_OPT=1`, `KAO_NO_JIT=1` | Without the optimizer (hence without the JIT), or without the JIT |
| `KAO_TRACE=last` | Keeps the last 40 calls and each thread's stack, printed on a memory fault (5 to 30 times slower) |
| `KAO_STACK=n` | Prints `n` functions of the stack with each error, and the stack of each panic |
| `KAO_THREADS=n` | Number of threads used to resolve names (at most 8 by default); 1: everything in sequence |
| `KAO_OPT_MAX=n` | Optimizes only n functions, to isolate a defect |
| `KAO_CODE=name` | Prints the code of a function, before and after optimization |
| `KAO_JIT_LOG=1`, `KAO_BRIDGE_LOG=1` | JIT failures; functions accepted or refused by the bridge |
| `MALLOC_PERTURB_=170` | (glibc) Scribbles over freed memory: reveals reads after free |
