//! Memory cleanup while the program is running.
mod common;

use std::process::Stdio;

use common::{Sample, text};

/// Endless `fork`s, so during the cleanups too, with code of the machine in the child.
const MAIN: &str = r#"
use std::{sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst}, time::{Duration, Instant}};
static TURNS: AtomicU64 = AtomicU64::new(0);
static STOP: AtomicBool = AtomicBool::new(false);
unsafe extern "C" { fn fork() -> i32; fn waitpid(p: i32, status: *mut i32, options: i32) -> i32; fn kill(p: i32, signal: i32) -> i32; fn _exit(code: i32) -> !; }
fn main() {
    let work = std::thread::spawn(|| { let mut n = 0u64; while !STOP.load(SeqCst) { n += (0..1000).map(|x| x ^ n).max().unwrap() & 1; TURNS.fetch_add(1, SeqCst); std::thread::sleep(Duration::from_millis(1)); } n > 0 });
    // On a busy machine, the start alone could take all the time.
    while TURNS.load(SeqCst) == 0 { std::thread::sleep(Duration::from_millis(1)); }
    let end = Instant::now() + Duration::from_secs(9);
    while Instant::now() < end {
        let p = unsafe { fork() };
        if p == 0 { let n: u32 = (0..500).map(|x| x * 2).sum(); unsafe { _exit((n != 249_500) as i32) } }
        let (start, mut status) = (Instant::now(), -1);
        while unsafe { waitpid(p, &mut status, 1) } == 0 {
            if start.elapsed() > Duration::from_secs(5) { unsafe { kill(p, 9); } println!("child stuck"); std::process::exit(1); }
            std::thread::sleep(Duration::from_micros(200));
        }
        assert_eq!(status, 0);
    }
    STOP.store(true, SeqCst);
    println!("done {}", work.join().unwrap());
}
"#;

#[test]
fn a_fork_survives_tidying() {
    let p = Sample::program("memory", MAIN);
    let runs: Vec<_> = [&["run"][..], &["run", "--eco"]]
        .into_iter()
        .map(|a| p.kaochbuan(a).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap())
        .collect();
    let outs: Vec<_> = runs.into_iter().map(|r| r.wait_with_output().unwrap()).collect();
    for o in outs {
        assert_eq!((text(&o.stdout).as_ref(), o.status.code()), ("done true\n", Some(0)), "{}", text(&o.stderr));
    }
}
