#!/usr/bin/env python3
"""Compares the hot reload of kaochbuan with that of Subsecond (Dioxus), on two copies of ripgrep.

    compare.py <ripgrep 15.1.0> <new work folder> <dx> [<kaochbuan>]

The delay goes from the write of a source file to the first run of the new code, whose time the program itself logs.
"""
import os, re, shutil, signal, statistics, subprocess, sys, time
from pathlib import Path

ROUNDS = 10
SEARCHES = 30
MAIN, DEEP = "crates/core/main.rs", "crates/searcher/src/lib.rs"

# Added to ripgrep's main.rs: real searches first, so that there is code to compare, then a loop that calls the markers.
# The closure must capture two references: Subsecond takes a closure of the size of a pointer for a function pointer.
BENCH = '''
#[inline(never)]
fn marker() -> u64 {
    1000
}
fn tick(last: &mut (u64, u64), count: &mut u64) {
    *count += 1;
    let now = (marker(), grep::searcher::deep());
    if now != *last {
        *last = now;
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let mut f = std::fs::OpenOptions::new().append(true).create(true).open("@LOG@").unwrap();
        writeln!(f, "{} {} {}", t, now.0, now.1).unwrap();
    }
}
fn bench() {
    let flags::ParseResult::Ok(args) = flags::parse() else { panic!() };
    let flags::Mode::Search(mode) = args.mode() else { panic!() };
    let mut times = vec![];
    for _ in 0..@SEARCHES@ {
        let t = std::time::Instant::now();
        search(&args, mode).unwrap();
        times.push(t.elapsed().as_micros().to_string());
    }
    std::fs::write("@SPEED@", times.join(" ")).unwrap();
    @CONNECT@
    let (mut last, mut count) = ((0, 0), 0);
    loop {
        @CALL@
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
}
'''


def prepare(source, work, name):
    """A copy of ripgrep that runs the benchmark instead of its usual `main`."""
    d, sub = work / name, name == "subsecond"
    shutil.copytree(source, d, ignore=shutil.ignore_patterns("target", ".git"))
    code = BENCH
    for key, value in {
        "@LOG@": str(work / f"{name}.log"), "@SPEED@": str(work / f"{name}.speed"), "@SEARCHES@": str(SEARCHES),
        "@CONNECT@": "dioxus_devtools::connect_subsecond();" if sub else "",
        "@CALL@": "dioxus_devtools::subsecond::call(|| tick(&mut last, &mut count));" if sub
        else "tick(&mut last, &mut count);",
    }.items():
        code = code.replace(key, value)
    head = "fn main() -> ExitCode {\n"
    text = (d / MAIN).read_text()
    assert head in text, "unexpected version of ripgrep"
    (d / MAIN).write_text(text.replace(head, head + "    bench();\n", 1) + code)
    with open(d / DEEP, "a") as f:
        f.write("\n/// Benchmark.\n#[inline(never)]\npub fn deep() -> u64 {\n    1000\n}\n")
    if sub:
        toml = (d / "Cargo.toml").read_text()
        toml = toml.replace("[dependencies]\n", '[dependencies]\ndioxus-devtools = "0.7.10"\n', 1)
        (d / "Cargo.toml").write_text(toml)
    return d


def memory(root):
    """Memory in MB (PSS) of a process and its descendants."""
    children, todo, total = {}, [root], 0
    for p in Path("/proc").glob("[0-9]*/stat"):
        try:
            children.setdefault(int(p.read_text().rsplit(")", 1)[1].split()[1]), []).append(int(p.parent.name))
        except OSError:
            pass
    while todo:
        pid = todo.pop()
        todo += children.get(pid, [])
        try:
            found = re.search(r"Pss:\s+(\d+)", Path(f"/proc/{pid}/smaps_rollup").read_text())
            total += int(found[1]) if found else 0
        except OSError:
            pass
    return total // 1024


def measure(work, name, d, command):
    log = work / f"{name}.log"
    log.write_text("")
    start = time.time_ns()
    with open(work / f"{name}.out", "w") as out:
        p = subprocess.Popen(command, cwd=d, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT,
                             start_new_session=True)

    def wait(column, value, limit):
        end = time.time() + limit
        while time.time() < end and p.poll() is None:
            for line in log.read_text().splitlines():
                fields = line.split()
                if len(fields) == 3 and (value is None or int(fields[column]) == value):
                    return int(fields[0])
            time.sleep(0.005)
        raise SystemExit(f"{name}: no answer, see {work / name}.out")

    try:
        print(f"{name}\n  ready, {SEARCHES} searches included: {(wait(0, None, 240) - start) / 1e9:.1f} s", flush=True)
        time.sleep(3)
        value = 2000
        for file, column in (MAIN, 1), (DEEP, 2):
            original, times = (d / file).read_text(), []
            for _ in range(ROUNDS):
                value += 1
                t = time.time_ns()
                (d / file).write_text(re.sub(r"(?m)^    1000$", f"    {value}", original))
                times.append((wait(column, value, 10) - t) / 1e6)
                time.sleep(1.2)
            print(f"  {file}: median {statistics.median(times):.0f} ms, first {times[0]:.0f} ms", flush=True)
        speed = [int(x) / 1000 for x in (work / f"{name}.speed").read_text().split()]
        hot = statistics.median(speed[len(speed) // 2:])
        print(f"  search: first {speed[0]:.0f} ms, median of the second half {hot:.0f} ms")
        print(f"  memory: {memory(p.pid)} MB", flush=True)
    finally:
        # Never leave a watcher behind: it would write to the log of the next measurement.
        try:
            os.killpg(p.pid, signal.SIGTERM)
            p.wait(10)
        except (ProcessLookupError, subprocess.TimeoutExpired):
            pass


def main():
    if len(sys.argv) not in (4, 5):
        raise SystemExit(__doc__)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit("stopped"))
    source, work, dx = (Path(a).resolve() for a in sys.argv[1:4])
    vm = Path(sys.argv[4] if len(sys.argv) == 5 else Path(__file__).parents[2] / "target/release/kaochbuan").resolve()
    work.mkdir(parents=True)
    shutil.copytree(source / "crates", work / "corpus")
    args = ["-j1", "-c", "fn", str(work / "corpus")]
    measure(work, "kaochbuan", prepare(source, work, "kaochbuan"), [vm, "watch", "--bin", "rg", "--", *args])
    measure(work, "subsecond", prepare(source, work, "subsecond"),
            [dx, "serve", "--hot-patch", "--linux", "--interactive", "false", "--open", "false",
             "--args=" + " ".join(args)])


main()
