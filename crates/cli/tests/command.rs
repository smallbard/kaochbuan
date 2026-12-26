//! `std::process::Command`: the two ways to start a program (`posix_spawn` and `fork`), and `exec`.
use std::{path::PathBuf, process::Command};

const MAIN: &str = r#"
use std::{io::{Read, Write}, process::{Command, Stdio}, os::unix::process::{CommandExt, ExitStatusExt}};
fn main() {
    println!("{:?}", Command::new("/bin/true").status());
    println!("{:?}", Command::new("sh").args(["-c", "exit 3"]).status().unwrap().code());
    let o = Command::new("sh").args(["-c", "echo $A; pwd; echo err >&2"]).env("A", "hello").current_dir("/usr").output().unwrap();
    println!("{:?}", o);
    let mut c = Command::new("tr").args(["a-z", "A-Z"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    c.stdin.take().unwrap().write_all(b"abc\n").unwrap();
    let mut s = String::new(); c.stdout.take().unwrap().read_to_string(&mut s).unwrap();
    println!("{s:?} {:?}", c.wait().unwrap().success());
    println!("{:?}", Command::new("/does/not/exist").spawn().map(|_| ()).map_err(|e| e.kind()));
    println!("{:?}", Command::new("env").env_clear().env("X", "1").output().map(|o| String::from_utf8(o.stdout)));
    let mut c = Command::new("sleep").arg("10").process_group(0).spawn().unwrap(); println!("{:?}", c.try_wait()); c.kill().unwrap(); println!("{:?}", c.wait().unwrap().signal());
    let v = vec![1u32, 2, 3];
    let o = unsafe { Command::new("sh").args(["-c", "echo child"]).pre_exec(move || { println!("before {}", v.iter().sum::<u32>()); std::io::stdout().flush() }).output() };
    println!("{o:?}");
    println!("{:?}", unsafe { Command::new("true").pre_exec(|| Err(std::io::Error::from_raw_os_error(13))).status() }.map_err(|e| e.raw_os_error()));
    println!("{:?}", Command::new("true").uid(unsafe { getuid() }).status());
    let r = std::panic::catch_unwind(|| Command::new("sh").arg("-c").arg("exit 0").exec_or());
    println!("{}", r.is_ok());
    std::io::stdout().flush().unwrap();
    println!("never {:?}", Command::new("echo").arg("replaced").exec());
}
unsafe extern "C" { fn getuid() -> u32; }
trait E { fn exec_or(&mut self) -> bool; }
impl E for Command { fn exec_or(&mut self) -> bool { self.status().unwrap().success() } }
"#;

/// Eight threads start programs while others allocate and take locks; at the end, `exec` outside
/// the main thread.
const THREADS: &str = r#"
use std::{collections::HashMap, io::{Read, Write}, os::unix::process::{CommandExt, ExitStatusExt}, process::{Command, Stdio}, sync::{Arc, Mutex, atomic::{AtomicBool, AtomicU64, Ordering::SeqCst}}, thread};
fn output_of(c: &mut Command) -> String { let o = c.output().unwrap(); format!("{:?} {}", o.status.code(), String::from_utf8(o.stdout).unwrap().trim()) }
fn work(k: u64, turn: u64) -> String {
    match (k + turn) % 6 {
        0 => output_of(Command::new("sh").args(["-c", "echo $K; exit 3"]).env("K", format!("{k}-{turn}"))),
        // `fork`, then code of the VM in the child: allocations, formatting and tables.
        1 => { let v: Vec<u64> = (0..k + 5).collect(); unsafe { output_of(Command::new("echo").arg("child").pre_exec(move || { let m: HashMap<u64, String> = v.iter().map(|x| (*x, format!("<{x}>"))).collect(); let n: usize = m.values().map(|s| s.len()).sum(); std::io::stdout().write_all(format!("before {} {n}\n", m.len()).as_bytes()) })) } }
        2 => { let mut c = Command::new("tr").args(["a-z", "A-Z"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            let mut i = c.stdin.take().unwrap(); let w = thread::spawn(move || { for n in 0..2000 { writeln!(i, "line {n}").unwrap(); } });
            let mut s = String::new(); c.stdout.take().unwrap().read_to_string(&mut s).unwrap(); w.join().unwrap(); format!("{} {} {}", s.len(), s.ends_with("LINE 1999\n"), c.wait().unwrap()) }
        3 => { let mut c = Command::new("sleep").arg("30").process_group(0).spawn().unwrap(); c.kill().unwrap(); format!("{:?}", c.wait().unwrap().signal()) }
        4 => format!("{:?}", unsafe { Command::new("true").pre_exec(move || Err(std::io::Error::from_raw_os_error(10 + k as i32))).status() }.map_err(|e| e.raw_os_error())),
        _ => format!("{:?}", Command::new("/does/not/exist").spawn().map(|_| ()).map_err(|e| e.kind())),
    }
}
fn main() {
    let (done, noise) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicU64::new(0)));
    let lock = Arc::new(Mutex::new(HashMap::new()));
    let background: Vec<_> = (0..3u64).map(|k| { let (done, noise, lock) = (done.clone(), noise.clone(), lock.clone()); thread::spawn(move || { let mut n = k; while !done.load(SeqCst) { let s: Vec<String> = (0..50).map(|i| format!("{i}{n}")).collect(); *lock.lock().unwrap().entry(k).or_insert(0) += s.len(); noise.fetch_add(1, SeqCst); n += 1; } }) }).collect();
    let t: Vec<_> = (0..8u64).map(|k| thread::spawn(move || (0..12).map(|i| work(k, i)).collect::<Vec<_>>())).collect();
    for (k, t) in t.into_iter().enumerate() { for (i, l) in t.join().unwrap().iter().enumerate() { println!("{k} {i} {l}"); } }
    done.store(true, SeqCst); for f in background { f.join().unwrap(); }
    println!("{}", noise.load(SeqCst) > 0);
    std::io::stdout().flush().unwrap();
    // `exec` outside the main thread replaces the whole process.
    let _ = thread::spawn(|| { println!("never {:?}", Command::new("echo").arg("replaced").exec()) }).join();
}
"#;

/// A child created by `fork` keeps the signal handlers of its parent, and each process receives only its own signals.
const SIGNALS: &str = r#"
use std::{sync::atomic::{AtomicI32, Ordering::SeqCst}, time::Duration};
static SEEN: AtomicI32 = AtomicI32::new(0);
extern "C" fn seen(s: i32) { SEEN.fetch_add(s, SeqCst); }
unsafe extern "C" { fn signal(s: i32, h: usize) -> usize; fn fork() -> i32; fn kill(p: i32, s: i32) -> i32; fn waitpid(p: i32, st: *mut i32, o: i32) -> i32; fn _exit(c: i32) -> !; }
fn wait_for(n: i32) -> i32 { for _ in 0..500 { if SEEN.load(SeqCst) >= n { break; } std::thread::sleep(Duration::from_millis(10)); } SEEN.load(SeqCst) }
fn main() { unsafe {
    signal(15, seen as *const () as usize);
    let p = fork();
    if p == 0 {
        // A handler of the parent, then one of its own, then those of a grandchild.
        if wait_for(15) != 15 { _exit(1) }
        signal(10, seen as *const () as usize); kill(std::process::id() as i32, 10);
        if wait_for(25) != 25 { _exit(2) }
        let q = fork();
        if q == 0 { _exit(if wait_for(35) == 35 { 7 } else { 3 }) }
        kill(q, 10); let mut st = 0; waitpid(q, &mut st, 0); _exit((st >> 8) + SEEN.load(SeqCst))
    }
    kill(p, 15);
    let mut st = 0; waitpid(p, &mut st, 0);
    println!("child {} parent {}", st >> 8, SEEN.load(SeqCst));
} }
"#;
#[test]
fn a_child_keeps_its_signal_handlers() { same_as_native("signals", SIGNALS); }

#[test]
fn commands_behave_as_in_native_code() { same_as_native("cases", MAIN); }
#[test]
fn commands_from_many_threads() { same_as_native("threads", THREADS); }

fn same_as_native(name: &str, main: &str) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("command-{name}-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"commands\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
    std::fs::write(dir.join("src/main.rs"), main).unwrap();
    let native = Command::new("cargo").args(["run", "--quiet", "--offline", "--target-dir"]).arg(dir.join("target")).current_dir(&dir).output().unwrap();
    let vm = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet", "--no-check"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stderr));
    assert_eq!(String::from_utf8_lossy(&vm.stdout), String::from_utf8_lossy(&native.stdout), "{}", String::from_utf8_lossy(&vm.stderr));
}
