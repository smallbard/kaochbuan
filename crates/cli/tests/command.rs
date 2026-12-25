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

#[test]
fn commands_behave_as_in_native_code() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("command-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"commande\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
    std::fs::write(dir.join("src/main.rs"), MAIN).unwrap();
    let native = Command::new("cargo").args(["run", "--quiet", "--offline", "--target-dir"]).arg(dir.join("target")).current_dir(&dir).output().unwrap();
    let vm = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet", "--no-check"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stderr));
    assert_eq!(String::from_utf8_lossy(&vm.stdout), String::from_utf8_lossy(&native.stdout), "{}", String::from_utf8_lossy(&vm.stderr));
}
