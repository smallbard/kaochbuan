//! Ménage de la mémoire pendant que le programme tourne.
use std::{path::PathBuf, process::Command};

/// Des `fork` sans arrêt, donc aussi pendant les ménages, avec du code de la machine dans l'enfant.
const MAIN: &str = r#"
use std::time::{Duration, Instant};
unsafe extern "C" { fn fork() -> i32; fn waitpid(p: i32, status: *mut i32, options: i32) -> i32; fn kill(p: i32, signal: i32) -> i32; fn _exit(code: i32) -> !; }
fn main() {
    let end = Instant::now() + Duration::from_secs(9);
    let work = std::thread::spawn(move || { let mut n = 0u64; while Instant::now() < end { n += (0..1000).map(|x| x ^ n).max().unwrap() & 1; std::thread::sleep(Duration::from_millis(1)); } n > 0 });
    while Instant::now() < end {
        let p = unsafe { fork() };
        if p == 0 { let n: u32 = (0..500).map(|x| x * 2).sum(); unsafe { _exit((n != 249_500) as i32) } }
        let (start, mut status) = (Instant::now(), -1);
        while unsafe { waitpid(p, &mut status, 1) } == 0 {
            if start.elapsed() > Duration::from_secs(5) { unsafe { kill(p, 9); } println!("enfant bloqué"); std::process::exit(1); }
            std::thread::sleep(Duration::from_micros(200));
        }
        assert_eq!(status, 0);
    }
    println!("fini {}", work.join().unwrap());
}
"#;

#[test]
fn a_fork_survives_tidying() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("memory-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"menage\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
    std::fs::write(dir.join("src/main.rs"), MAIN).unwrap();
    let runs: Vec<_> = [&["run"][..], &["run", "--eco"]].into_iter().map(|a| Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(a).arg(&dir).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap()).collect();
    let outs: Vec<_> = runs.into_iter().map(|r| r.wait_with_output().unwrap()).collect();
    let _ = std::fs::remove_dir_all(&dir);
    for o in outs { assert_eq!((String::from_utf8_lossy(&o.stdout).as_ref(), o.status.code()), ("fini true\n", Some(0)), "{}", String::from_utf8_lossy(&o.stderr)); }
}
