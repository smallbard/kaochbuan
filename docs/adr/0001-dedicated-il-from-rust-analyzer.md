# ADR 0001: a dedicated IL, produced from rust-analyzer

- **Status:** accepted
- **Date:** 2026-12-23

## Context

kaochbuan aims to reduce the wait between a change to Rust code and its execution. Goal: less than
100 ms between saving a file and replacing the function in the running program,
on a project the size of ripgrep.

Going through rustc costs at least as much as `cargo check`. We therefore measured what
rust-analyzer kept in memory can do (median wall-clock times on ripgrep, idle machine).

| Modification | MIR of the function | MIR of the workspace | `cargo check` | `cargo build` |
|---|---|---|---|---|
| Body, crate `rg` | 12 ms | 34 ms | 224 ms | 465 ms |
| Body, crate `searcher` | 10 ms | 33 ms | 401 ms | 677 ms |
| New `pub` function, crate `searcher` | 8 ms | 33 ms | 398 ms | 672 ms |

These times include neither IL generation nor hot replacement.

We also ran 103 cases natively and then through rust-analyzer's MIR: 55 identical, 23 wrong, 25 failures.

- **Types and layouts:** no wrong method choice spotted in the cases that complete; the 5 layout
  cases are identical.
- **MIR generation:** it causes 10 of the 23 wrong results. Drop forgotten on assignment, wrong
  address with an overloaded `Deref`, reversed order in `a[i] += e`, temporaries dropped too late.
- **rust-analyzer's interpreter:** it causes 7 of them. The last 6 are unexplained.

## Decision

1. **rust-analyzer is the frontend**: parsing, macros, types and traits. Its MIR is not used, and
   we compute compound layouts ourselves (see "Results of step 1").
2. **We write our own translation** from its typed representation to a dedicated IL.
3. **The IL is explicit**: drops, bounds, overflows and cleanup after a panic all appear in it. The interpreter
   decides nothing.
4. **Mixed execution**: everything can be interpreted, including `std` and the dependencies. The dependencies chosen
   by the user run natively, in the same memory and with the same layouts (revised after
   step 3, see "Results of steps 2 to 5").
5. **`cargo check` runs in the background** and remains the arbiter: borrow checker, errors that rust-analyzer does
   not see, differences between rustc and the VM. It does not block execution.
   - **Triggering:** after a short pause without modifications, never on each keystroke. A new
     modification cancels the run in progress.
   - **Disabling:** possible through configuration, for example when the editor already runs `cargo check`. The VM
     then no longer reports the invalid code that rust-analyzer lets through.

```mermaid
flowchart LR
    F[Modified file] --> RA[resident rust-analyzer]
    F --> CC[cargo check in the background]
    RA --> T[Translation to IL]
    T --> IL[Cached generic IL]
    IL -->|hot replacement| TF
    subgraph P[Running program]
        TF[Function table] --> I[Interpreter, then JIT]
        I <-->|bridges| N[Native dependencies and std]
    end
```

### Shape of the IL

Typed, register-based, in basic blocks. Each local variable has a fixed slot in the frame, in native
memory, so its address can be passed to compiled code. Two levels:

- **Generic IL**: one Rust function = one IL function, with its type parameters. Unit of caching and
  reloading, identified by its hash.
- **Instantiated IL**: concrete types, offsets and calls resolved. Produced on the first call, the only one executed.

| Family | Instructions | Rule |
|---|---|---|
| Data | `move`, `copy`, `const`, `cast` | `move` makes the source unusable |
| Memory | `ref`, `ref mut`, `addr`, `load`, `store` | `store` never drops the old value |
| Computation | `add`, `lt`, `add.checked`… | Overflow is an explicit result |
| Aggregates | `make`, `field`, `discr`, `len` | Offsets resolved at instantiation |
| Lifetime | `drop`, `flag.set`, `flag.clear` | No drop anywhere else |
| Control | `goto`, `switch`, `assert`, `ret`, `resume` | `assert` carries bounds, divisions, overflows |
| Calls | `call`, `call.virtual`, `call.native` | Each call names its cleanup block |

Example, for `fn replace(v: &mut [Log], i: usize, n: Log) { v[i] = n; }`:

```
bb0:
    %len = len *%v
    %ok  = lt %i, %len
    assert %ok, bounds(%i, %len)     unwind bb3
    drop (*%v)[%i]           -> bb1  unwind bb2
bb1:
    store (*%v)[%i], move %n
    ret
bb2 (cleanup):
    store (*%v)[%i], move %n
    resume
bb3 (cleanup):
    drop %n                  -> bb4
bb4 (cleanup):
    resume
```

In debug mode, a verifier checks types, reads of moved values and double drops.

### Drops and temporaries

The translation tracks the state of each variable and field: initialized (drop at end of scope), moved (no
drop) or maybe moved (flag tested before the drop). The destruction of a type is an IL function
generated once per type.

| Construct | End of life of the temporary |
|---|---|
| `f(&g());`, `let _ = g();` | End of the statement |
| `let x = &g();` | End of the scope of `x` |
| Condition of `if` and `while`, operands of `&&` and `\|\|` | End of the condition or operand |
| `match g() { … }` | End of the statement containing the `match` |
| `if let`, 2024 edition | Before the `else` block |
| Last expression of a block, 2024 edition | Before the block's local variables |

### Native bridge

As the Rust ABI is not stable, the VM goes through a generated bridge crate, compiled by the same rustc and with
the same versions, options and `cfg` as the project, but optimized. Each function has a wrapper in it,
`extern "C" fn(args: *const *mut u8, ret: *mut u8, …) -> u8`. On loading, the VM compares the size and
alignment of each type with its own and refuses the functions that differ.

- **Choice:** only the dependencies named by `--native` are concerned, and only their hot functions.
- **On demand:** a missing bridge is compiled in the background, then reused in later runs. In the
  meantime, the function is interpreted.
- **Statics:** a function that touches a mutable `static` or a `thread_local` remains interpreted, because there
  would be two copies of it. `--native name!` lifts this rule for a dependency.
- **`dyn Trait`:** an object of the program is presented to native code by a proxy, which calls back the VM for
  each method. Accepted only as an argument, for a trait without parameters or associated types.
- **Panics:** the wrapper stops them and returns a code. The VM raises them again on its side, with their payload if it
  comes from the program, or their text if it comes from native code.
- **Still interpreted:** generics instantiated with a type or closure of the workspace, and functions
  with a type through which a `dyn` or a function pointer can be reached.

### C code of the project

Cargo compiles the dependencies' C code by running their `build.rs`, which happens on loading anyway. At the
first symbol missing from the process, the VM asks Cargo which libraries to link, gathers them into a shared object
in `~/.cache/kaochbuan/c` and loads it. `#[link(name = …)]` attributes are followed in the same way. A program without C
pays nothing; the others, about 65 ms per launch.

- **Hidden symbols:** many archives hide their symbols from other objects. The VM reads them from the full
  table of the gathered object, without confusing them with C `static` functions.
- **`--native`:** a function that calls this C code directly remains interpreted, because the bridge would link a second copy of it.
- **Modification:** a modified C file or `build.rs` restarts the program.

Tried with SQLite (`rusqlite`), zlib, `pcre2` and its JIT, `libgit2`, `stacker`, `ring` (AES-GCM,
ChaCha20, ECDSA, Ed25519) and in-memory TLS 1.2 and 1.3 connections with `rustls`: same output as native on
small programs.

### Patched copies of rust-analyzer

Three rust-analyzer crates, `hir-def`, `hir-expand` and `hir-ty`, are copied and patched in `vendor/`: their errors
corrupted the code before it reached the VM. The list of fixes is in [`vendor/README.md`](../../vendor/README.md).

### Reloading

Calls go through the function table. Modified entries change together; active frames
finish on the old version.

After rust-analyzer is updated, the VM compares the IL of the bodies it recomputed: only those that differ
are replaced. If something other than a body changes (constant, `impl`, `use`…), all the workspace code is
retranslated on demand. Workspace functions are never inlined into their callers.

| Change | Effect |
|---|---|
| Function body | Hot-replaced |
| Signature | Replaced together with all its callers |
| Function that no longer compiles | Replaced by a panic that displays the error |
| Captures of a closure, body of an `async fn` | Existing values keep the old code |
| Initial value of a `static` | Ignored until restart, with a warning |
| Fields or variants of a type | Restart |
| Syntax error | The previous version keeps running, the error is displayed |
| Function deleted or renamed | Removed; old code that still calls it keeps the old version |
| File added, deleted or renamed | Taken into account if a `mod` leads to it, ignored otherwise |
| `Cargo.toml`, `build.rs`, C file, file included by `include_str!` or `include_bytes!`, native dependency | Restart |

## Rejected alternatives

| Alternative | Reason |
|---|---|
| rust-analyzer's MIR as is | Wrong results without errors; no cleanup provided for in case of panic |
| rustc's MIR | The most reliable, but brings back the cost of `cargo check`. Remains the fallback if rust-analyzer's types cause problems |
| Cranelift as a rustc backend | About 7% of CPU saved on ripgrep's `build` |
| WASM | No Rust types or generics, and memory separate from native dependencies |
| Stack-based IL, like MSIL | More compact, but more instructions to interpret |
| Generics shared through dictionaries, like the CLR | Complicates the IL for an unproven gain |
| Freeing memory in the background, like a GC | Measured before direct calls: from 2% faster to 28% slower depending on the program. Never freeing is also slower, by 6 to 27% |

## Consequences

**Positive**

- The target delay becomes plausible, because neither cargo nor rustc is on the fast path.
- A program that only partly compiles can still run.
- The same IL can feed an interpreter and then a JIT.

**Negative**

- We must reproduce Rust's drop and temporary rules exactly.
- rustc and rust-analyzer are pinned as a pair of versions, and rust-analyzer's internal APIs change often.
- Code rejected by the borrow checker can run until `cargo check` gives its verdict, or without warning
  if it is disabled, with possible undefined behaviour.
- Iterators with closures are interpreted, including in hot loops.

## Validation

| Step | Content | Done when |
|---|---|---|
| 1. Core | IL, translation, interpreter | No divergence on the cases without allocation |
| 2. Minimal bridge | Native call, `dyn Trait` called back, panic in each direction | All three pass |
| 3. Generics and `std` | Instantiation and bridges on demand | All corpus cases are identical to native |
| 4. Reloading | File watching and function table | Less than 100 ms on ripgrep, idle machine |
| 5. JIT | Cranelift, hot and stable functions | Only if step 4 is too slow |

All five steps are done. The JIT was not needed for the reload delay; it was built for
execution speed.

### Results of step 1

Completed on 2026-12-23. The corpus went from 103 to 159 cases; 56 were added once the VM was written, to
check that it was not fitted to the first ones. Result: 154 identical to native, no divergence, 5 explicit
failures, all on `std` or dependencies (steps 2 and 3).

Three rust-analyzer defects are worked around:

- **Field order:** when the last field of a struct has a `?Sized` type, rustc keeps it last even
  if the concrete type is sized; rust-analyzer moves it. `RefCell<T>`, `Mutex<T>` and `array::IntoIter`
  are affected. Without a fix, sharing memory with native code would be impossible.
- **Specialization:** a method or associated type missing from the specialized implementation is not looked up
  in the parent implementation.
- **False type errors:** some equalities are not seen while the types are generic. We
  check them at instantiation.

Not done yet: the debug-mode IL verifier.

### Results of steps 2 to 5

Completed on 2026-12-23; direct calls and parallel threads added on 2026-12-24.

- **`std` and generics (3):** 191 corpus cases out of 191 are identical to native, with and without the optimizer or JIT.
  This includes threads, channels, `HashMap`, files and `catch_unwind`, with `std`'s real panic code. ripgrep
  runs entirely in the VM; its searches give the same lines as native in the tests we ran.
- **Bridge (2):** native call, `dyn Trait` called back and panic in each direction pass (`crates/cli/tests/bridge.rs`).
  As `std` and the dependencies can be interpreted, the bridge now only serves speed. On ripgrep it applies
  little: 8 functions accepted, 92 refused for `bstr`, `ignore` and `termcolor`.
- **Reloading (4):** 20 to 38 ms for a ripgrep function body, 48 to 91 ms for a
  rename or a `mod`, on a quiet machine, from the file notification to the new code being
  live. This delay includes 5 ms of waiting, because an editor writes in several goes.
- **JIT (5):** it compiles, on a separate thread, the functions that are already optimized and still hot. They
  call each other directly, reading the current code from the function table: a reload
  therefore takes effect at the next call. For a panic, a function not yet compiled or a requested stop, the machine
  code withdraws and the interpreter finds the stack it would have had: panics and reloading thus have only
  one implementation.
- **Allocator:** machine code calls `alloc`, `dealloc` and `realloc` directly, which removes 9 to 41% of the
  time of the four allocation programs. It no longer checks the `Layout`: a faulty `unsafe` has undefined
  behaviour, as natively, where the interpreter can report an error.
- **`std` intrinsics:** reading or assembling a wide pointer (`len`, slicing) is a copy that
  the optimizer understands. Machine code itself performs `copy`, `copy_nonoverlapping`, `select_unpredictable` and
  `[x; n]`: in place up to 64 bytes of known size, otherwise through `memmove` or `memset`.
- **Vectors:** machine code itself performs the common operations on 16 bytes, and keeps them in vector registers. Each
  one went through a helper function, lane by lane: 87% of the time of a ripgrep search, which went from 74 to 8 ms.
  The others (conversions, reductions, instructions known only by their `link_name`) still do.
- **Integers and memory:** the same goes for the intrinsics on bits (`count_ones`, `leading_zeros`, `rotate_left`…),
  saturating arithmetic and comparisons of memory, which took 30% of the time of a text program.
- **Registers read in another size** than they were written stay in the processor, thanks to shifts. Through the memory,
  a large read waits for the end of the small writes before it.
- **Floating-point numbers** stay in the registers of their own. Going through an integer register before and after each
  computation took a third of the time of the matrices.
- **Limits:** the optimizer remembers that an unsigned integer is less than a constant, after a test, a mask, a remainder
  or a conversion. The bounds checks and overflow checks already guaranteed disappear. This makes optimizing the text
  program 25% longer.
- **Innermost loops,** of a single block: what does not change from one turn to the next is computed before the loop,
  and an element of a local array always found at the same place, such as `r[i][j]` in a loop on `k`, stays in a
  register. Arrays reached through a pointer, such as those of a `Vec`, do not benefit from it.
- **Direct calls:** the first three arguments and the result go through registers. The caller reads a single address,
  which always leads somewhere: without machine code, to a function that refuses the call and leaves it to the
  interpreter. The function called checks the stack and the requests to stop itself, and a function that calls nothing
  checks nothing. Before, the caller did all of this, with eight reads of the memory.
- **Inlining:** functions of up to 200 operations are copied into their callers, against 50 before. A direct call cost
  about 2.5 ns then, and calls took nearly half the time of the text program. Not counting the paths that lead to a panic in
  this size was tried: no gain, for twice the time spent optimizing. The new limit has a price when a program warms up:
  in ripgrep, 0.14 s more on the first search and 0.07 s on the next nine together, for no gain once warm.
- **Second optimization:** a function with several loops becomes hot in the first one, when what the next ones call has
  never run. These calls used to stay calls forever. Now, once one of these functions is compiled, its callers are
  optimized again at their next call, three times at most; the old machine code remains in service meanwhile. A loop that
  never ends does not benefit from it.
- **Tests:** `Option<&T>` and the like are tested directly on the pointer, and each side of a test remembers its result.
- **Registers:** the address of a variable often only goes to its `drop`. If a short loop modifies it, a copy is dropped
  instead, and the variable can stay in a register. Around an allocation, the values wait in the frame if they are more
  than four. Doing the same around direct calls was tried: the sort took 40% longer.
- **Threads:** already translated code runs in parallel, without locks. Translating, optimizing and querying
  rust-analyzer remain reserved for one thread at a time. A reload waits for each thread to reach a
  checkpoint (call or loop iteration); with 8 threads busy computing, it took 7 ms on a small program.

| Modification on ripgrep | Measured delay |
|---|---|
| Body, crate `rg` | 20 to 21 ms (47 ms on the first reload) |
| Body, crate `searcher` | 23 to 27 ms |
| Body, crate `printer` | 35 to 38 ms |
| Function renamed, crate `rg` | 48 to 58 ms |
| File and its `mod` added, crate `rg` | 68 to 80 ms |
| File and its `mod` removed, crate `rg` | 84 to 91 ms |

Four or five measurements per row. When the list of items in a crate changes, rust-analyzer reanalyzes all of its bodies already
in use: the VM spreads this work over at most 8 threads. On a heavily loaded machine, these last three cases
took 170 to 220 ms. A deleted file waits 20 ms longer, because some editors delete it before writing it again.

The first launch remains slower: about 1 s to load ripgrep into rust-analyzer, then 2 s of
translation for a small search. Modifying a type goes through this again.

Other rust-analyzer defects worked around: `format_args!` extends its temporaries incorrectly, a `#[cfg]` before an
element of `vec![…]` is attached to the wrong place, and nested `std` macros (`syscall!`, `dlsym!`) are lost.

Known limits:

- Linux x86-64 only.
- All atomic operations use the strictest ordering: rust-analyzer does not give the program's. An
  ordering that is too weak in the program may therefore go unnoticed.
- A static whose initialization calls a function that mentions it could be seen incomplete by another
  thread, if that thread calls the same function at that moment. Never encountered.
- A panic that crosses an `extern "C"` function becomes an error.
- Signal handlers run on a separate thread: `raise` can return before the handler has finished.
- `asm!` is accepted only without instructions, as an optimization barrier.
- `#[global_allocator]` is ignored: the VM keeps its own allocator.
- Link options from `build.rs` (`rustc-link-arg`) are ignored, and C code requires a `cc` command.
- `#[target_feature]`: processors are seen as limited to SSE2.

### Execution speed

Fourteen small programs, minimum CPU time, everything run by the VM including `std`. Median of three
runs on 2026-12-24, lightly loaded machine.

| Program | × native debug | × native release |
|---|---|---|
| Iterators and closures | 0.04 | 6 |
| `for` over a range | 0.1 | 1 |
| `std` sort | 0.1 | 4 |
| `Vec`: `push` and sum | 0.2 | 4 |
| Sieve (indexed accesses) | 0.6 | 2 |
| Text reading | 0.6 | 12 |
| Small `Vec`s kept then freed | 0.7 | 1 |
| Arithmetic | 0.8 | 1 |
| Floating-point matrices | 0.9 | 22 |
| Short strings (`to_string`) | 0.9 | 4 |
| One `Box` per iteration | 1.2 | 4 |
| Tree of `Box`es | 1.4 | 2 |
| Virtual calls | 1.7 | 2 (0.5 depending on the native binary, which takes 24 or 112 µs) |
| Recursive calls | 2.3 | 5 |
| **Geometric mean** | **0.5** | **3** |

Without the four allocation programs, added afterwards, the means are 0.4 and 4.

A fifteenth program, the search for a byte with `memchr`, was added on 2026-12-31: 0.1 × debug and 8 × release, against
6 and 335 before the machine code knew vectors. The times of the others did not change.

Later the same day, with the other intrinsics, the operations on constants simplified and more inlining (median
of three runs, idle machine): text reading went from 9.1 to 4.2 µs (4 × release), the search from 5.3 to 1.9 µs
(3 × release), `Vec` from 9.8 to 6.4 µs (3 × release), the sort from 24.5 to 20.1 µs (3 × release). The geometric mean
of the fifteen programs went from 3.5 to 2.8 × release.

Floating-point registers, limits and innermost loops then took the matrices from 10.0 to 3.6 µs (8 × release) and the
sieve from 14.7 to 13.0 µs, for a geometric mean of 2.6 × release.

The new direct calls took recursive calls from 55.5 to 41.5 µs (3 × release), virtual calls from 53 to 37 µs
(1.5 × release) and the tree of `Box`es from 399 to 351 µs, for a geometric mean of 2.4 × release. The sieve went back
from 13.0 to 14.6 µs, although the instructions of its inner loop are the same: only their place in memory changed.

Two programs on iterators were then added. Five usual loops on slices, one after the other, went from 219 to 17.4 µs
(3 × release) and filling vectors from 13.8 to 9.4 µs (3 × release); the sort gained 29%, `Vec` 13% and the text 10%. The
geometric mean of the 17 programs went from 2.9 to 2.35 × release, and that of the first 15 from 2.4 to 2.3. Allocating
`Box`es takes about 10% longer in the bench, but only because of the place of the native code in memory: adding an
unused function to the previous version slows it down almost as much, and the `kaochbuan` command shows no difference.
In ripgrep, the optimizer works 0.14 s more, for about 0.05 s on the first search and 0.03 s on the next nine
together; once warm, a search takes 3% less time.

The optimizer was then made lighter without changing a single instruction of what it produces, checked on 29,000
functions optimized by both versions: each block is simplified once instead of twice, dead blocks and registers that
nothing names are no longer analyzed, and the analyses no longer build lists for each instruction. In ripgrep (median of
eight runs), it went from 0.94 to 0.54 s, the first search from 1.75 to 1.50 s and the next nine together from 0.32 to
0.22 s: less than before the work on iterators.

The machine code then learned to do several turns of a loop at a time, on vectors of 16 bytes. Before an innermost loop,
it computes how many turns are certain to be ordinary (no end, no overflow of a counter, no overlap between what is read
and written) and does them by packets; the loop itself, unchanged, does the rest, and is the only one to leave, to panic
and to pause. Nothing changes in the interpreter or in the optimizer. This covers sums, `filter` and `map` on ranges and
slices, and filling a `Vec`; not searches, `max`, filtered `collect`s or sums of floating-point numbers, whose order
matters. Chains of iterators went from 9.9 to 3.2 µs (1.7 × release), loops on slices from 17.4 to 8.6 µs (1.4 ×),
filling vectors from 9.1 to 6.4 µs (2 ×) and the sum of a `Vec` from 5.9 to 4.3 µs (1.6 ×), for a geometric mean of the 17
programs from 2.3 to 2.0 × release. The other programs did not change, nor did ripgrep, cold or warm.

On the first ten programs, the means were 50 and 530 without IL optimization, 10 and 86 with
the optimizer but no JIT, 1.0 and 10 when each call went back through the interpreter (14 and 29 for recursive
calls), and 0.6 and 6 when the `std` intrinsics on pointers and memory went through a
helper function (30 × release for the sort, 60 for text reading). The weak points are now
floating-point matrices and text reading.

With several threads, measured once or twice on 16 cores shared with other programs:

| Program | 1 thread | 8 threads |
|---|---|---|
| Hash tables and sorting, 48 tasks | 2.5 s | 0.39 s (× 6.4; native × 7.8) |
| ripgrep, 44,000 Rust files, loading included | 45 s | 12 s (46 s with the former global lock) |

This decision is to be reviewed if:

- the full delay exceeds half that of `cargo check`;
- rust-analyzer gets a type or method wrong at a troublesome rate;
- most modifications require recompiling the bridge.

## Open questions

- Can a `TypeId` computed by the VM be identical to rustc's? Otherwise `Any` fails at the boundary.
- Where do the 6 unexplained wrong results come from? At least one (`for` over an array) comes from the
  layout error described above.
- Do the gains hold on a large project with many proc-macros?

Measurements can be reproduced with [`bench/`](../../bench/README.md).
