# ADR 0003: `async` becomes a state machine in the IL

- **Status:** accepted
- **Date:** 2026-12-24
- **Complements:** [ADR 0001](0001-dedicated-il-from-rust-analyzer.md)

## Context

The VM rejects any program that uses `async`: rust-analyzer gives the type of a future, but neither its executable
body nor its memory layout. Yet a future is an ordinary value. It can be moved before its first
`poll`, dropped at any `.await`, refer to itself once pinned, and be stored in another
future, a `Box` or a `dyn Future`.

## Decision

1. **Each `async` body is translated once into IL**, like a closure that takes its captures by value, with one
   extra instruction: `yield`, which has two successors, resumption and abandonment.
2. **A pass then turns it into two ordinary IL functions**: `poll` and the destruction of the future. This
   pass comes after the one for drops: drop flags are therefore preserved like the other variables.
3. **The future contains its state, its captures and the variables that survive an `.await`.** There is no hidden
   allocation. The interpreter, the optimizer and the JIT do not change.

| State | `poll` | Destruction |
|---|---|---|
| Never started | Runs the beginning of the body | Drops the captures |
| Suspended at `.await` number k | Resumes after it | Drops what is live at that point, in Rust's order |
| Finished | Panics, same message as rustc | Nothing |
| Interrupted by a panic | Panics, same message as rustc | Nothing: unwinding has already dropped everything |

`poll` records "interrupted" on entry, then the real state on exit: a panic therefore needs no handling of its own.

### What is preserved

A variable is preserved if it is read after an `.await`, or if its address was taken before it. Its accesses then
target the future directly: its address no longer moves as long as the future is pinned.

Two preserved variables share their slot if they are never needed at the same time. Without this, the size of a
future would double at each level of a function that awaits two others.

### Reloading

The rule of ADR 0001 applies: a future that already exists keeps the old code. As a future contains those it awaits,
the rule spreads step by step: a function that returns a modified future keeps its old version for its
old callers. The ordinary functions that an old future calls do pick up their new code.

An old future may need code that none had reached yet, such as its own destruction. This code is
therefore translated just before the modifications are applied, while the old source is known, for all the futures
in the modified files and those that contain them.

## Rejected alternatives

| Alternative | Reason |
|---|---|
| Whole frame kept in the future | Simpler, but each future would contain all the temporaries of its body and of those it awaits |
| Frame on the heap, behind a pointer | Fixed size and easier reloading, but one allocation per call, and an error where `size_of_val` and `Box::pin` give the real size natively |
| One stack per future | Addresses would change when the future is moved before its first `poll`, and an abandoned future would have to unwind a stopped stack |
| rust-analyzer's MIR | It does not translate `async` bodies |

## Consequences

- **Type sizes:** `size_of_val` of a future is consistent within the VM, but differs from rustc, whose algorithm
  depends on its MIR. A program that prints or checks this size behaves differently than natively. rustc does not
  guarantee it from one version to the next either.
- **Native bridge:** a future of the program cannot be passed to a native function, because its layout is not
  rustc's. Generic functions instantiated with it remain interpreted, as for a closure.
- **Reloading:** a task that has been running since startup, such as a server's loop, keeps the old code of the
  `async` functions it awaits directly. The program must be restarted to see it change.
- **Translation:** knowing the size of a future requires translating its body, and those of the futures it contains, as soon
  as the function that creates it is translated.

## Limits

- Unstable generators (`gen`, `async gen`, `#[coroutine]`) are rejected with a clear error.
- This early translation stops at 4000 functions and only follows the modified files. An old future that reaches
  code left out of it stops with a clear error: the source of that version no longer exists.
