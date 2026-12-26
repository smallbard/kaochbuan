//! `kaochbuan test`: the same verdicts as `cargo test`, and nothing left out in silence.
mod common;

use std::{
    process::{Child, Command, Output},
    sync::mpsc::Receiver,
    time::Duration,
};

use common::{Sample, alone, follow, kaochbuan, package, text};

const LIB: &str = r##"
//! ```
//! assert!(true);
//! ```
pub fn add(a: u32, b: u32) -> u32 { a + b }
pub fn seen_as_test() -> bool { cfg!(test) }
#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
    static COUNT: AtomicU32 = AtomicU32::new(0);
    fn secret() -> u32 { COUNT.fetch_add(1, SeqCst); 3 }
    #[test] fn private() { assert_eq!(add(1, 2), secret()) }
    #[test] fn only_this_crate() { assert!(seen_as_test()); assert!(!helper::seen_as_test()) }
    #[test] #[should_panic(expected = "a \"quoted\" (text)")] fn panics() { panic!("a \"quoted\" (text), and more") }
    #[test] #[should_panic(expected = "this")] fn panics_otherwise() { panic!("that") }
    #[test] #[should_panic] fn does_not_panic() {}
    #[test] #[ignore = "slow"] fn ignored() { panic!() }
    #[cfg_attr(all(), ignore)] #[test] fn ignored_too() { panic!() }
    #[test] fn result() -> Result<(), String> { Err("returned".into()) }
    #[test] fn r#match() { println!("captured") }
    macro_rules! many { ($($n:ident)*) => { $(#[test] fn $n() { assert_eq!(stringify!($n).len(), 3) })* } }
    many!(one two three);
    mod deeper { #[test] fn place() { assert!(std::path::Path::new("src/lib.rs").exists()); assert_eq!(std::env::var("CARGO_PKG_NAME").unwrap(), "sample") } }
}
"##;

fn sample(name: &str) -> Sample {
    Sample::new(
        name,
        &[
            (
                "Cargo.toml",
                &alone(
                    "sample",
                    "[features]\nextra = []\n[dev-dependencies]\nhelper = { path = \"helper\" }\n[[test]]\nname = \"gated\"\nrequired-features = [\"extra\"]\n[[test]]\nname = \"own\"\nharness = false\n",
                ),
            ),
            ("helper/Cargo.toml", &package("helper", "")),
            ("helper/src/lib.rs", "pub fn seen_as_test() -> bool { cfg!(test) }\n"),
            ("src/lib.rs", LIB),
            (
                "src/main.rs",
                "fn main() {}\n#[test] fn in_binary() { assert!(cfg!(test) && !sample::seen_as_test()) }\n",
            ),
            ("tests/api.rs", "#[test] fn outside() { assert!(sample::add(2, 2) == 4 && !sample::seen_as_test()) }\n"),
            ("tests/gated.rs", "#[test] fn gated() {}\n"),
            ("tests/own.rs", "fn main() { println!(\"test own ... ok\") }\n"),
            ("tests/program.rs", "#[test] fn program() { assert!(!env!(\"CARGO_BIN_EXE_sample\").is_empty()) }\n"),
        ],
    )
}
fn vm(p: &Sample, args: &[&str]) -> Output {
    kaochbuan().arg("test").args(args).current_dir(&p.dir).output().unwrap()
}
fn verdicts(o: &Output) -> Vec<String> {
    let mut v: Vec<String> = text(&o.stdout)
        .lines()
        .filter(|l| l.starts_with("test ") && l.contains(" ... ") && !l.contains(" (line "))
        .map(str::to_owned)
        .collect();
    v.sort();
    v
}

#[test]
fn same_verdicts_as_cargo() {
    let p = sample("test-verdicts");
    let native = Command::new("cargo")
        .args(["test", "--offline", "--no-fail-fast"])
        .env("CARGO_TARGET_DIR", p.dir.join("target"))
        .current_dir(&p.dir)
        .output()
        .unwrap();
    let vm = vm(&p, &["--no-fail-fast"]);
    let (mut wanted, log) = (verdicts(&native), text(&vm.stderr));
    assert!(wanted.len() > 15, "{}", text(&native.stderr));
    wanted.retain(|l| l != "test program ... ok");
    assert_eq!(verdicts(&vm), wanted, "{log}");
    assert_eq!((vm.status.code(), native.status.code()), (Some(101), Some(101)));
    // What is left to cargo is named.
    for l in [
        "not run: documentation of sample: use `cargo test --doc`",
        "not run: tests/gated.rs: needs the feature `extra`",
        "not run: tests/program.rs: needs a compiled binary of the package",
        "failed: unit tests of src/lib.rs",
        "cargo check: ok",
    ] {
        assert!(log.contains(l), "`{l}` not in {log}");
    }
}

#[test]
fn a_choice_of_tests() {
    let p = sample("test-choice");
    let o = vm(&p, &["--no-check", "--lib", "tests::private", "--", "--exact"]);
    assert_eq!(verdicts(&o), ["test tests::private ... ok"], "{}", text(&o.stderr));
    assert!(o.status.success());
    let o = vm(&p, &["--no-check", "--test", "api"]);
    assert_eq!(verdicts(&o), ["test outside ... ok"], "{}", text(&o.stderr));
    let o = vm(&p, &["--no-check", "--test", "missing"]);
    assert!(!o.status.success() && text(&o.stderr).contains("no target"), "{}", text(&o.stderr));
    // The first target that fails is the last one.
    let o = vm(&p, &["--no-check"]);
    assert!(text(&o.stderr).contains("not run: tests/api.rs: after a failure"), "{}", text(&o.stderr));
}

/// Three ways to believe that all is well.
#[test]
fn no_false_success() {
    // `asm!` with instructions cannot run: it makes the test panic, which it expects.
    let p = Sample::new(
        "test-trap",
        &[
            ("Cargo.toml", &alone("sample", "")),
            ("src/lib.rs", "#[test] #[should_panic] fn trap() { unsafe { std::arch::asm!(\"nop\") }; panic!() }\n"),
        ],
    );
    let o = vm(&p, &["--no-check"]);
    assert_eq!(o.status.code(), Some(101), "{}", text(&o.stderr));
    assert!(text(&o.stderr).contains("code that cannot run"), "{}", text(&o.stderr));
    // Code that runs here, but that rustc rejects.
    p.write("src/lib.rs", "#[test] fn moved() { let v = vec![1]; let w = v; assert_eq!(v.len(), w.len()) }\n");
    let o = vm(&p, &[]);
    assert_eq!(verdicts(&o), ["test moved ... ok"], "{}", text(&o.stderr));
    assert_eq!(o.status.code(), Some(101));
    assert!(text(&o.stderr).contains("error[E0382]"), "{}", text(&o.stderr));
    // A dependency that takes the place of `test`.
    let p = Sample::new(
        "test-harness",
        &[
            (
                "Cargo.toml",
                &alone("sample", "[dev-dependencies]\ntest = { path = \"harness\", package = \"harness\" }\n"),
            ),
            ("harness/Cargo.toml", &package("harness", "")),
            ("harness/src/lib.rs", ""),
            ("src/lib.rs", "#[test] fn one() {}\n"),
        ],
    );
    let o = vm(&p, &["--no-check"]);
    assert!(
        text(&o.stderr).contains("not run: unit tests of src/lib.rs: has its own test harness"),
        "{}",
        text(&o.stderr)
    );
    let p = Sample::new(
        "test-own-harness",
        &[
            ("Cargo.toml", &alone("sample", "[lib]\nharness = false # comment\n")),
            ("src/lib.rs", "#[cfg(test)] fn main() {}\n#[test] fn one() {}\n"),
        ],
    );
    let o = vm(&p, &["--no-check"]);
    assert!(
        text(&o.stderr).contains("not run: unit tests of src/lib.rs: has its own test harness"),
        "{}",
        text(&o.stderr)
    );
}

/// `--watch`: what it writes, until the tests of a target are over.
struct Watch {
    child: Child,
    lines: Receiver<String>,
}
impl Watch {
    fn new(p: &Sample, args: &[&str]) -> Watch {
        let mut c = kaochbuan();
        c.args(["test", "--watch", "--no-check"]).args(args).current_dir(&p.dir);
        let (child, lines) = follow(&mut c);
        Watch { child, lines }
    }
    /// Everything until a line that contains `end`.
    fn until(&self, end: &str) -> String {
        let mut all = String::new();
        loop {
            match self.lines.recv_timeout(Duration::from_secs(60)) {
                Ok(l) => all += &format!("{l}\n"),
                Err(e) => panic!("no `{end}`: {e}\n{all}"),
            }
            if all.lines().next_back().is_some_and(|l| l.contains(end)) {
                // The two outputs do not have the same pipe.
                while let Ok(l) = self.lines.recv_timeout(Duration::from_millis(100)) {
                    all += &format!("{l}\n");
                }
                return all;
            }
        }
    }
}
impl Drop for Watch {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[test]
fn watched_tests_follow_the_sources() {
    let lib = |body: &str, tests: &str| {
        format!(
            "mod other;\npub struct Shape {{ pub side: u8 }}\npub fn area(s: &Shape) -> u32 {{ {body} }}\npub fn unused() -> u32 {{ 1 }}\n#[cfg(test)] mod tests {{ use super::*;\n{tests}\n}}\n"
        )
    };
    let (good, one) =
        ("s.side as u32 * s.side as u32", "#[test] fn square() { assert_eq!(area(&Shape { side: 3 }), 9) }");
    // Everything that a test leaves behind and that the next run must not see.
    let messy = "#[test] fn messy() { use std::sync::atomic::*; static N: AtomicU32 = AtomicU32::new(0); assert_eq!(N.fetch_add(1, Ordering::SeqCst), 0); std::env::set_current_dir(\"/\").unwrap(); let l = std::net::TcpListener::bind(\"127.0.0.1:0\").unwrap(); std::thread::spawn(move || l.accept()); }";
    let two = format!("{one} {messy}");
    let p = Sample::new(
        "test-watch",
        &[("Cargo.toml", &alone("sample", "")), ("src/lib.rs", &lib(good, &two)), ("src/other.rs", "")],
    );
    let w = Watch::new(&p, &["--lib"]);
    let expect = |end: &str, wanted: &[&str]| {
        let all = w.until(end);
        for l in wanted {
            assert!(all.contains(l), "`{l}` not in {all}");
        }
        all
    };
    expect(": ok, in", &["test tests::square ... ok", "test tests::messy ... ok"]);
    p.write("src/lib.rs", &lib("s.side as u32 * 4", &two));
    expect(": failed, in", &["test tests::square ... FAILED", "test tests::messy ... ok", "left: 12"]);
    p.write("src/lib.rs", &lib(good, &two));
    expect(": ok, in", &["test tests::square ... ok", "test tests::messy ... ok"]);
    // The list of tests follows: one appears, then another one disappears.
    let new = format!("{two} #[test] fn new() {{ assert_eq!(unused(), 1) }}");
    p.write("src/lib.rs", &lib(good, &new));
    expect(": ok, in", &["test tests::new ... ok", "3 passed"]);
    let new = new.replace(messy, "");
    p.write("src/lib.rs", &lib(good, &new));
    expect(": ok, in", &["test tests::new ... ok", "2 passed"]);
    // A type changes: here, no run in progress can hold a value of the old one.
    p.write("src/lib.rs", &lib(good, &new).replace("side: u8", "side: u64"));
    let all = expect(": ok, in", &["type Shape changed", "2 passed"]);
    assert!(!all.contains("restarting"), "{all}");
    // A syntax error does not lose anything, and a run that never ends gives way to the next version.
    p.write("src/lib.rs", "pub fn area(");
    expect("the previous version keeps running", &[]);
    p.write("src/lib.rs", &lib("loop {}", &new));
    expect("running 2 tests", &[]);
    p.write("src/lib.rs", &lib(good, &new));
    expect(": ok, in", &["2 passed"]);
}

/// Tests that do not use what changed are not run again, and this is said.
#[test]
fn watched_tests_unused_change() {
    let lib = |n: u32| {
        format!(
            "pub fn used() -> u32 {{ 1 }}\npub fn unused() -> u32 {{ {n} }}\n#[test] fn one() {{ assert_eq!(used(), 1) }}\n"
        )
    };
    let p = Sample::new("test-watch-unused", &[("Cargo.toml", &alone("sample", "")), ("src/lib.rs", &lib(1))]);
    let w = Watch::new(&p, &[]);
    w.until(": ok, in");
    // Until the process has all that the tests use, it runs them each time.
    let mut last = String::new();
    for n in 2..30 {
        std::thread::sleep(Duration::from_millis(500));
        p.write("src/lib.rs", &lib(n));
        last = w.until("unit tests of src/lib.rs: ");
        if last.contains("not run again, they do not use what changed") {
            break;
        }
    }
    assert!(last.contains("not run again, they do not use what changed"), "{last}");
    p.write("src/lib.rs", &lib(1).replace("{ 1 }\npub fn unused", "{ 2 }\npub fn unused"));
    let all = w.until(": failed, in");
    assert!(all.contains("test one ... FAILED"), "{all}");
}
