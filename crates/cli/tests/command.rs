//! `std::process::Command` : les deux façons de lancer un programme (`posix_spawn` et `fork`), et `exec`.
use std::{path::PathBuf, process::Command};

const MAIN: &str = r#"
use std::{io::{Read, Write}, process::{Command, Stdio}, os::unix::process::{CommandExt, ExitStatusExt}};
fn main() {
    println!("{:?}", Command::new("/bin/true").status());
    println!("{:?}", Command::new("sh").args(["-c", "exit 3"]).status().unwrap().code());
    let o = Command::new("sh").args(["-c", "echo $A; pwd; echo err >&2"]).env("A", "bonjour").current_dir("/usr").output().unwrap();
    println!("{:?}", o);
    let mut c = Command::new("tr").args(["a-z", "A-Z"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    c.stdin.take().unwrap().write_all(b"abc\n").unwrap();
    let mut s = String::new(); c.stdout.take().unwrap().read_to_string(&mut s).unwrap();
    println!("{s:?} {:?}", c.wait().unwrap().success());
    println!("{:?}", Command::new("/n/existe/pas").spawn().map(|_| ()).map_err(|e| e.kind()));
    println!("{:?}", Command::new("env").env_clear().env("X", "1").output().map(|o| String::from_utf8(o.stdout)));
    let mut c = Command::new("sleep").arg("10").process_group(0).spawn().unwrap(); println!("{:?}", c.try_wait()); c.kill().unwrap(); println!("{:?}", c.wait().unwrap().signal());
    let v = vec![1u32, 2, 3];
    let o = unsafe { Command::new("sh").args(["-c", "echo fils"]).pre_exec(move || { println!("avant {}", v.iter().sum::<u32>()); std::io::stdout().flush() }).output() };
    println!("{o:?}");
    println!("{:?}", unsafe { Command::new("true").pre_exec(|| Err(std::io::Error::from_raw_os_error(13))).status() }.map_err(|e| e.raw_os_error()));
    println!("{:?}", Command::new("true").uid(unsafe { getuid() }).status());
    let r = std::panic::catch_unwind(|| Command::new("sh").arg("-c").arg("exit 0").exec_or());
    println!("{}", r.is_ok());
    std::io::stdout().flush().unwrap();
    println!("jamais {:?}", Command::new("echo").arg("remplacé").exec());
}
unsafe extern "C" { fn getuid() -> u32; }
trait E { fn exec_or(&mut self) -> bool; }
impl E for Command { fn exec_or(&mut self) -> bool { self.status().unwrap().success() } }
"#;

/// Huit threads lancent des programmes pendant que d'autres allouent et prennent des verrous ; à la fin, `exec` hors
/// du thread principal.
const THREADS: &str = r#"
use std::{collections::HashMap, io::{Read, Write}, os::unix::process::{CommandExt, ExitStatusExt}, process::{Command, Stdio}, sync::{Arc, Mutex, atomic::{AtomicBool, AtomicU64, Ordering::SeqCst}}, thread};
fn sortie(c: &mut Command) -> String { let o = c.output().unwrap(); format!("{:?} {}", o.status.code(), String::from_utf8(o.stdout).unwrap().trim()) }
fn travail(k: u64, tour: u64) -> String {
    match (k + tour) % 6 {
        0 => sortie(Command::new("sh").args(["-c", "echo $K; exit 3"]).env("K", format!("{k}-{tour}"))),
        // `fork`, puis du code de la VM dans le fils : allocations, formats et tables.
        1 => { let v: Vec<u64> = (0..k + 5).collect(); unsafe { sortie(Command::new("echo").arg("fils").pre_exec(move || { let m: HashMap<u64, String> = v.iter().map(|x| (*x, format!("<{x}>"))).collect(); let n: usize = m.values().map(|s| s.len()).sum(); std::io::stdout().write_all(format!("avant {} {n}\n", m.len()).as_bytes()) })) } }
        2 => { let mut c = Command::new("tr").args(["a-z", "A-Z"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            let mut i = c.stdin.take().unwrap(); let w = thread::spawn(move || { for n in 0..2000 { writeln!(i, "ligne {n}").unwrap(); } });
            let mut s = String::new(); c.stdout.take().unwrap().read_to_string(&mut s).unwrap(); w.join().unwrap(); format!("{} {} {}", s.len(), s.ends_with("LIGNE 1999\n"), c.wait().unwrap()) }
        3 => { let mut c = Command::new("sleep").arg("30").process_group(0).spawn().unwrap(); c.kill().unwrap(); format!("{:?}", c.wait().unwrap().signal()) }
        4 => format!("{:?}", unsafe { Command::new("true").pre_exec(move || Err(std::io::Error::from_raw_os_error(10 + k as i32))).status() }.map_err(|e| e.raw_os_error())),
        _ => format!("{:?}", Command::new("/n/existe/pas").spawn().map(|_| ()).map_err(|e| e.kind())),
    }
}
fn main() {
    let (fin, bruit) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicU64::new(0)));
    let verrou = Arc::new(Mutex::new(HashMap::new()));
    let fond: Vec<_> = (0..3u64).map(|k| { let (fin, bruit, verrou) = (fin.clone(), bruit.clone(), verrou.clone()); thread::spawn(move || { let mut n = k; while !fin.load(SeqCst) { let s: Vec<String> = (0..50).map(|i| format!("{i}{n}")).collect(); *verrou.lock().unwrap().entry(k).or_insert(0) += s.len(); bruit.fetch_add(1, SeqCst); n += 1; } }) }).collect();
    let t: Vec<_> = (0..8u64).map(|k| thread::spawn(move || (0..12).map(|i| travail(k, i)).collect::<Vec<_>>())).collect();
    for (k, t) in t.into_iter().enumerate() { for (i, l) in t.join().unwrap().iter().enumerate() { println!("{k} {i} {l}"); } }
    fin.store(true, SeqCst); for f in fond { f.join().unwrap(); }
    println!("{}", bruit.load(SeqCst) > 0);
    std::io::stdout().flush().unwrap();
    // `exec` hors du thread principal remplace tout le processus.
    let _ = thread::spawn(|| { println!("jamais {:?}", Command::new("echo").arg("remplacé").exec()) }).join();
}
"#;

#[test]
fn commands_behave_as_in_native_code() { same_as_native("cas", MAIN); }
#[test]
fn commands_from_many_threads() { same_as_native("threads", THREADS); }

fn same_as_native(name: &str, main: &str) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("command-{name}-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"commande\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
    std::fs::write(dir.join("src/main.rs"), main).unwrap();
    let native = Command::new("cargo").args(["run", "--quiet", "--offline", "--target-dir"]).arg(dir.join("target")).current_dir(&dir).output().unwrap();
    let vm = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet", "--no-check"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stderr));
    assert_eq!(String::from_utf8_lossy(&vm.stdout), String::from_utf8_lossy(&native.stdout), "{}", String::from_utf8_lossy(&vm.stderr));
}
