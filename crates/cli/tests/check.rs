//! What `cargo check` says while a program runs, and when it cannot run.
mod common;

use std::{
    sync::mpsc::Receiver,
    time::{Duration, Instant},
};

use common::{Sample, follow, text};

fn looped(step: &str) -> String {
    format!(
        "{step}\nfn main() {{ let mut n = 0; loop {{ n = std::hint::black_box(n) % 9; let _ = std::panic::catch_unwind(|| step(n)); n += 1; std::thread::sleep(std::time::Duration::from_millis(20)); }} }}\n"
    )
}
/// Lines up to the next verdict, included.
fn verdict(lines: &Receiver<String>) -> Vec<String> {
    let end = Instant::now() + Duration::from_secs(60);
    let mut seen = vec![];
    while let Ok(l) = lines.recv_timeout(end.saturating_duration_since(Instant::now())) {
        let done = l.contains("] cargo check: ");
        seen.push(l);
        if done {
            return seen;
        }
    }
    panic!("no verdict: {seen:#?}");
}
fn has(lines: &[String], what: &str) {
    assert!(lines.iter().any(|l| l.contains(what)), "`{what}` not in {lines:#?}");
}

fn each_change_gets_a_verdict(name: &str, options: &[&str]) {
    let p = Sample::program(&format!("check-{name}"), &looped("fn step(n: u32) -> u32 { n + 1 }"));
    let (mut child, lines) = follow(&mut p.kaochbuan(&[&["watch"], options].concat()));
    let last = |l: Vec<String>, what: &str| assert!(l.last().unwrap().contains(what), "`{what}`: {l:#?}");
    // Before any change.
    last(verdict(&lines), "cargo check: ok");
    p.write("src/main.rs", &looped("fn step(n: u32) -> u32 { \"bad\" }"));
    let l = verdict(&lines);
    has(&l, "src/main.rs:1:26: error[E0308]");
    last(l, "cargo check: 1 error (see above)");
    // kaochbuan accepts this one.
    p.write("src/main.rs", &looped("fn step(n: u32) -> u32 { let v = vec![n]; let w = v; v[0] + w[0] }"));
    let l = verdict(&lines);
    has(&l, "error[E0382]");
    last(l, "cargo check: 1 error (see above)");
    p.write("src/main.rs", &looped("fn step(n: u32) -> u32 { let unused = 1; n + 2 }"));
    last(verdict(&lines), "cargo check: ok, 1 warning");
    let _ = child.kill();
    let _ = child.wait();
}
#[test]
fn watch_gives_a_verdict() {
    each_change_gets_a_verdict("watch", &[]);
}
#[test]
fn watch_gives_a_verdict_in_a_session() {
    each_change_gets_a_verdict("session", &["--service"]);
}

#[test]
fn run_explains_code_that_cannot_run() {
    let p = Sample::program("check-run", "");
    for (main, short, help) in [
        (
            "fn main() { let n: String = \"bad\"; println!(\"{n}\"); }\n",
            "src/main.rs:1:29: error[E0308]",
            "to_string()",
        ),
        (
            "fn f() { \nfn main() { println!(\"a\"); }\n",
            "error: this file contains an unclosed delimiter",
            "unclosed delimiter",
        ),
    ] {
        p.write("src/main.rs", main);
        for service in [&[][..], &["--service"]] {
            let run = |more: &[&str]| {
                let o = p.kaochbuan(&[&["run"], service, more].concat()).output().unwrap();
                // In a session, code that cannot be translated panics.
                assert!(matches!(o.status.code(), Some(1 | 101)), "{}", text(&o.stderr));
                text(&o.stderr).into_owned()
            };
            let e = run(&["--quiet"]);
            assert!(e.contains(short) && e.contains("cargo check: 1 error (see above)"), "{service:?}: {e}");
            let e = run(&["--full-errors"]);
            assert!(e.contains("--> src/main.rs:") && e.contains(help), "{service:?}: {e}");
            let e = run(&["--no-check"]);
            assert!(!e.contains("cargo check"), "{service:?}: {e}");
        }
    }
}

/// The program sees neither the checker nor its end among its children.
#[test]
fn the_check_is_not_a_child_of_the_program() {
    let main = r#"
unsafe extern "C" { fn waitpid(p: i32, s: *mut i32, o: i32) -> i32; }
fn main() {
    let start = std::time::Instant::now();
    let r = unsafe { waitpid(-1, std::ptr::null_mut(), 0) };
    println!("{r} {:?} {}", std::io::Error::last_os_error().raw_os_error(), start.elapsed().as_millis() < 1000);
}
"#;
    let p = Sample::program("check-child", main);
    let o = p.kaochbuan(&["run"]).output().unwrap();
    assert_eq!(text(&o.stdout), "-1 Some(10) true\n");
    // The program is short: either the verdict, or the reason why there is none.
    let e = text(&o.stderr);
    assert!(e.contains("cargo check: ok") || e.contains("cargo check: not finished"), "{e}");
}

/// Without an error of rustc, cargo itself says what is wrong.
#[test]
fn a_failure_of_cargo_is_shown() {
    let p = Sample::program("check-cargo", &looped("fn step(n: u32) -> u32 { n + 1 }"));
    p.write("build.rs", "fn main() { if std::path::Path::new(\"stop\").exists() { panic!(\"stopped here\") } }\n");
    p.write("stop", "");
    let (mut child, lines) = follow(&mut p.kaochbuan(&["watch"]));
    let l = verdict(&lines);
    has(&l, "stopped here");
    has(&l, "cargo check: failed (see above)");
    let _ = child.kill();
    let _ = child.wait();
}
