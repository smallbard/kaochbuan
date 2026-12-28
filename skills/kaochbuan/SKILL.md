---
name: kaochbuan
description: See the effect of each edit of a Rust project within a second or two, without compiling, with the `kaochbuan` command. Change a running program without losing its state, run a few tests again after each edit, follow the same project in several git worktrees at once. Use it when a server, a simulation, a game or a slow-starting Rust program has to be modified while it runs, when `cargo test` takes several seconds after each edit, when several agents or worktrees work on one Rust project, when the user mentions kaochbuan or hot reload in a Cargo project, or to read the output of `kaochbuan`.
---

# kaochbuan

kaochbuan runs a Cargo project from its sources, without compiling it, and applies each edit to what is running. It is a
prototype for Linux x86-64, tested with Rust 1.101 only. The code runs more slowly than when it is compiled: the gain comes
from what is not started again. cargo still decides whether the work is correct.

## Choose the tool

| Situation | Command |
|---|---|
| A program to modify while it runs, or slow to reach the point to observe | `kaochbuan watch` |
| The same, when the project has several worktrees or is launched often | `kaochbuan watch --service` |
| A few tests to run after each of several edits, and `cargo test` takes more than about 2 s after an edit | `kaochbuan test --watch` |
| The same, when the project has several worktrees | `kaochbuan test --watch --service` |
| A single run of the tests, or the whole suite before the end of the work | `cargo test` |
| Speed measurements, release behaviour, documentation tests, tests that launch the compiled binary | cargo |

What kaochbuan saves is the compilation and the link after each edit. It pays for that once, when it loads the project: 5 s
for ripgrep, 20 s for ruff. So keep one process for the whole loop. `kaochbuan test` without `--watch` loads the project
each time, and loses against cargo. Start it in the background as soon as you know which tests you need, then read the code
while it loads. For one or two obvious edits, cargo is as good: its first build takes no longer.

The very first launch of a project also builds its macros and learns what the tests use: 50 s until the first answer, for
three worktrees of ruff at the same time. `project ready in …` does not count this wait, nor the first run of the tests.

As an example, after an edit in the largest crate of ruff, one test takes 1.9 s with `test --watch` and 4 to 6 s with cargo;
93 tests take 2.8 s. In a small package, where cargo needs less than a second, use cargo.

## Change a running program

1. Start it in the background, with its output in a file outside the project:

       kaochbuan watch [--bin <name>] [<project>] [-- <arguments>] > <log> 2>&1 &

2. Wait until it is loaded with `scripts/verdict.sh`, given by its full path: it is in the folder of this skill.

       <skill>/scripts/verdict.sh watch <log> 0

3. For each edit, note the length of the log **before** editing, then wait for what comes after it. Otherwise you may read
   the answer to the previous version.

       wc -l < <log>                     # for example 412
       # edit, save
       <skill>/scripts/verdict.sh watch <log> 412

4. Observe the program itself. `reloaded in …` only says that the new code is in place, and the script does not know when a
   server listens. Looking can change the state, such as a request that is counted.
5. Stop it with `kill` on its process when you have finished: it never ends by itself. Note `$!` at launch, without `setsid`
   in front, which would give another process: `kaochbuan list` does not show the one to stop.
6. Run `cargo test`, or at least `cargo check`, before you say that the work is done.

The exit code of the script: 0 if all is well, 1 if a test fails or if there is an error, 2 if there was no answer in time
(100 s, or the last argument) or if kaochbuan saw no change in the code: look at `git diff`, an edit made by a script may
have missed. It waits for rustc too; with `--fast` as its first argument, it does not, and answers in much less than a second
for a small program.

### What an edit keeps, and what it does not change

| Edit | Effect on the running program |
|---|---|
| Body or signature of a function, new function | Used from the next call |
| Function in progress, such as `main` or its loop | The call in progress keeps the old code, even if the log says `reloaded in …: main`. A delay or a constant written in this loop needs a restart |
| Closure or future that already exists | Keeps the old code, and so do the `async` functions that the loop of a server awaits directly |
| New `static` | Initialized with its value when the new code uses it |
| Value of an existing `static` or type of its content | The old value stays, with a warning in the log |
| Fields or variants of a type, `Cargo.toml`, `build.rs`, file read by `include_str!` or `include_bytes!` | The program restarts: **its state is lost** |
| Syntax error | Nothing is applied |
| Type error | The function panics if it is called, which can end the program and lose its state |

If the state matters:

- Save only code that compiles: if in doubt, run `cargo check` on a copy first. Make edits that depend on each other in
  one write of the file.
- First see if what you need can be computed from the state that is still there: it then covers what happened before the
  edit. Otherwise, use a new `static` instead of a new field. It begins now.
- What the program did not record is lost, such as the time at which it started: say so. The process is that of kaochbuan,
  which started a few seconds before the program.
- If the task requires a change that restarts the program, tell the user before you make it.

If an edit seems to have no effect, look for one of these cases before you doubt your code.

## Several worktrees

With `--service`, a service keeps the project loaded, and each worktree gets its own process from it, in about a second for
ripgrep instead of five. Each one sees only the edits of its own worktree, and an error in one does not reach the others.

    cd <worktree> && kaochbuan watch --service [--bin <name>] [-- <arguments>] > <log of this worktree> 2>&1 &

- The service starts by itself. `KAO_SERVICE=1` has the same effect as the option.
- Launch from the folder of the worktree, with one log each: `kaochbuan list` shows the programs by the folder that they
  were launched from.
- A program that leaves threads behind, such as those of `rayon`, is loaded again at each edit without the service: 19 s
  for ruff, against 2 to 5 s with it. Prefer `--service` for these, even with one worktree.
- Two servers cannot listen on the same port: give each worktree its own, as well as its own database if it writes there.
- To finish, `kill` only the process that you launched. `kaochbuan stop` ends the programs of **all** the worktrees and
  projects, including those of other agents: leave it to the user. `kaochbuan list` can still show your program for a few
  seconds. The project stays in memory for the next launch, and leaves it after 30 minutes without a program.
- `kaochbuan test --watch --service` does the same for the tests, with one process and one log for each worktree. For ruff,
  once the project is loaded, three worktrees give their first answer in 10 to 14 s, and hold about 8 GB. The very first
  time, they took up to 20 GB: look at the memory that is free before you launch more of them.
- `kaochbuan list` counts the shared memory again for each program: do not add its figures.

## Loop on a few tests

    kaochbuan test --watch -p <package> [--lib | --test <name>] [<filter>] > <log> 2>&1 &

Then follow the same steps, with `verdict.sh --fast test <log> …` while you look for the solution: rustc needs a few seconds
more. Before you say that it works, call it without `--fast`, then run `cargo test` for the rest: it compiles the project the
first time.

Choose a filter that keeps only the tests that you need. The first edit is slower than the next ones.

## Read the output

There are two independent answers, in any order. Both are needed: kaochbuan runs code that the borrow checker rejects, so a
test can pass in a project that does not compile.

| Line | Meaning |
|---|---|
| `[kaochbuan] reloaded in …: <functions>` | These functions are replaced. New ones are not listed |
| `[kaochbuan] restarting: …` | The program starts again, without its state |
| `[kaochbuan] …; the previous version keeps running` | Syntax error: nothing was applied |
| `[kaochbuan] <function> cannot be translated and will panic` | Type error, or a limit of kaochbuan if rustc accepts the code |
| `[kaochbuan] cargo check: ok` | rustc accepts the project. Before the line of your edit, it speaks of the previous version |
| `[kaochbuan] cargo check: 1 error (see above)` | It does not: the errors are just above, one line each |
| `[kaochbuan] <target>: ok, in …; waiting for a change` | The tests of this target pass |
| `[kaochbuan] <target>: failed, in …` | At least one fails, see `failures:` above |
| `[kaochbuan] <target>: not run again, they do not use what changed` | Its last answer still holds |
| `[kaochbuan] not run: …` | Left to cargo, never counted as a success |

`--full-errors` gives the complete messages of rustc. Do not use `--quiet` or `--no-check`: they remove the lines to wait
for. `running 0 tests` with an exit code of 0 means that the filter matches nothing.

## When cargo and kaochbuan disagree

cargo is right. Do not change correct code to please kaochbuan: go on with cargo, and tell the user about the difference.
Usual causes:

- A test that gives itself a delay: the code runs more slowly here, above all the first time.
- `code that cannot run`: a limit, such as an `impl` written in a function for a type of another crate, or `asm!`.
- Snapshots and data files read by the tests are not watched: save a source file to run the tests again.
- `[profile.test]` and `overflow-checks = false` are ignored.
