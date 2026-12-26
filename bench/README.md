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

## Correctness test

    $X exact conformance                 # the whole corpus (230 cases) on the kaochbuan VM
    $X exact conformance drops:: --il    # filter by name, with our IL
    $X exact conformance drops:: --ra    # rust-analyzer's MIR interpreter; --mir prints its MIR
    KAO_TRACE=1 $X exact conformance drops::boxed_dyn   # call trace on stderr

`conformance/` contains cases that return a trace (values, drop order). Each case is run
natively, then by the VM. "DIVERGENT" = wrong result without an error;
"échec" (failure) = no result. A divergence can come from the translation **or** from the interpreter: read the IL to decide.

Each case also goes through a machine that optimizes and compiles everything from the second call on.

    $X scan conformance                  # macros that rust-analyzer does not resolve, in the whole crate graph
    $X types <project> [crate]           # expressions of local code whose type rust-analyzer does not find

Useful variables, also for `kaochbuan`:

| Variable | Effect |
|---|---|
| `KAO_NO_OPT=1`, `KAO_NO_JIT=1` | Without the optimizer (hence without the JIT), or without the JIT |
| `KAO_TRACE=fin` | Keeps the last 40 calls and each thread's stack, printed on a memory fault (5 to 30 times slower) |
| `KAO_PILE=n` | Prints `n` functions of the stack with each error, and the stack of each panic |
| `KAO_THREADS=n` | Number of threads used to resolve names (at most 8 by default); 1: everything in sequence |
| `KAO_OPT_MAX=n` | Optimizes only n functions, to isolate a defect |
| `KAO_CODE=name` | Prints the code of a function, before and after optimization |
| `KAO_JIT_LOG=1`, `KAO_PONT_LOG=1` | JIT failures; functions accepted or refused by the bridge |
| `MALLOC_PERTURB_=170` | (glibc) Scribbles over freed memory: reveals reads after free |
