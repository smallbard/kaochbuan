//! Programs started by the service: same behavior as without it, and worktrees that share a base.
use std::{io::{BufRead, BufReader, Read, Write}, os::unix::process::ExitStatusExt, path::{Path, PathBuf}, process::{Child, Command, Output, Stdio}, sync::mpsc::{Receiver, channel}, time::{Duration, Instant}};

const MAIN: &str = r#"
use std::io::Read;
mod helper;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a[0].as_str() {
        "say" => {
            let mut t = String::new();
            std::io::stdin().read_to_string(&mut t).unwrap();
            println!("{} | {t} | {:?} | {}", helper::text(), std::env::var("KAO_TRIAL").ok(), std::env::current_dir().unwrap().display());
            println!("{} | {} | {}", env!("CARGO_MANIFEST_DIR"), include_str!("../note.txt").trim(), helper::place());
            std::process::exit(7);
        }
        "abort" => { unsafe extern "C" { fn raise(s: i32) -> i32; } unsafe { raise(6); } }
        "signal" => { println!("ready"); std::thread::sleep(std::time::Duration::from_secs(60)); }
        _ => loop { println!("{}", helper::text()); std::thread::sleep(std::time::Duration::from_millis(20)); },
    }
}
"#;
const HELPER: &str = "pub fn text() -> &'static str { \"A\" }\npub fn place() -> String { std::panic::Location::caller().file().to_owned() }\n";

/// A repository, its cache and therefore its service, all to itself.
struct Repo { dir: PathBuf }
impl Drop for Repo { fn drop(&mut self) { let _ = self.command(&["stop"], &self.dir).output(); let _ = std::fs::remove_dir_all(&self.dir); } }
impl Repo {
    fn new(name: &str) -> Repo {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("service-{name}-{}", std::process::id()));
        let r = Repo { dir };
        let a = r.tree("a");
        std::fs::create_dir_all(a.join("src")).unwrap();
        std::fs::write(a.join("Cargo.toml"), "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
        std::fs::write(a.join("Cargo.lock"), "version = 4\n\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(a.join("note.txt"), "note A\n").unwrap();
        std::fs::write(a.join("src/main.rs"), MAIN).unwrap();
        std::fs::write(a.join("src/helper.rs"), HELPER).unwrap();
        r.git(&["init", "-q"]);
        r.git(&["add", "."]);
        r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "sample"]);
        r
    }
    fn tree(&self, n: &str) -> PathBuf { self.dir.join(n) }
    fn git(&self, a: &[&str]) { assert!(Command::new("git").args(a).current_dir(self.tree("a")).status().unwrap().success()); }
    fn command(&self, a: &[&str], cwd: &Path) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_kaochbuan"));
        c.args(a).current_dir(if cwd.is_dir() { cwd } else { Path::new("/") }).env("KAO_CACHE", self.dir.join("cache")).env("KAO_IDLE", "60").env("KAO_TRIAL", "yes");
        c
    }
    fn say(&self, tree: &str) -> (Output, String) {
        let mut c = self.command(&["run", "--quiet", "--service", ".", "--", "say"], &self.tree(tree)).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        c.stdin.take().unwrap().write_all(b"input").unwrap();
        let o = c.wait_with_output().unwrap();
        let t = String::from_utf8_lossy(&o.stdout).into_owned();
        (o, t)
    }
    fn expected(&self, tree: &str, text: &str, note: &str) -> String {
        let d = self.tree(tree).canonicalize().unwrap();
        let d = d.display();
        format!("{text} | input | Some(\"yes\") | {d}\n{d} | {note} | {d}/src/helper.rs\n")
    }
    fn check(&self, tree: &str, text: &str, note: &str) {
        let (o, t) = self.say(tree);
        assert_eq!(t, self.expected(tree, text, note), "{}", String::from_utf8_lossy(&o.stderr));
        assert_eq!(o.status.code(), Some(7));
    }
    fn bases(&self) -> usize { String::from_utf8_lossy(&self.command(&["list"], &self.dir).output().unwrap().stdout).lines().filter(|l| l.contains(": base ")).count() }
    fn watch(&self, tree: &str) -> (Kill, Receiver<String>) {
        let mut c = self.command(&["watch", "--no-check", "--service", ".", "--", "repeat"], &self.tree(tree)).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let (tx, rx) = channel();
        for r in [Box::new(c.stdout.take().unwrap()) as Box<dyn Read + Send>, Box::new(c.stderr.take().unwrap())] {
            let tx = tx.clone();
            std::thread::spawn(move || BufReader::new(r).lines().map_while(Result::ok).for_each(|l| { let _ = tx.send(l); }));
        }
        (Kill(c), rx)
    }
}
struct Kill(Child);
impl Drop for Kill { fn drop(&mut self) { let _ = self.0.kill(); let _ = self.0.wait(); } }
fn expect(r: &Receiver<String>, what: &str) {
    let end = Instant::now() + Duration::from_secs(60);
    let mut last = String::new();
    while let Ok(l) = r.recv_timeout(end.saturating_duration_since(Instant::now())) { if l == what { return; } last = l; }
    panic!("`{what}` never appeared; last line: {last}");
}

#[test]
fn worktrees_share_one_base() {
    let r = Repo::new("shared");
    r.check("a", "A", "note A");
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    r.git(&["worktree", "add", "-q", "--detach", "../c"]);
    // One more source and one more file: the worktree is a modification of the other.
    std::fs::write(r.tree("b/src/helper.rs"), HELPER.replace("\"A\"", "more::B").replace("pub fn place", "#[path = \"more.rs\"] mod more;\npub fn place")).unwrap();
    std::fs::write(r.tree("b/src/more.rs"), "pub const B: &str = \"B\";\n").unwrap();
    // A different included file: the whole project is reloaded.
    std::fs::write(r.tree("c/note.txt"), "note C\n").unwrap();
    std::fs::write(r.tree("c/src/helper.rs"), HELPER.replace("\"A\"", "\"C\"")).unwrap();
    // Another manifest, one more local dependency and a macro: the graph changes, not the identity of the files.
    r.git(&["worktree", "add", "-q", "--detach", "../d"]);
    std::fs::create_dir_all(r.tree("d/sub/src")).unwrap();
    std::fs::write(r.tree("d/sub/Cargo.toml"), "[package]\nname = \"sub\"\nversion = \"0.1.0\"\nedition = \"2024\"\n").unwrap();
    std::fs::write(r.tree("d/sub/src/lib.rs"), "pub fn text() -> &'static str { concat!(\"D\", env!(\"CARGO_PKG_NAME\")) }\n").unwrap();
    std::fs::write(r.tree("d/Cargo.toml"), std::fs::read_to_string(r.tree("a/Cargo.toml")).unwrap() + "[dependencies]\nsub = { path = \"sub\" }\n").unwrap();
    std::fs::write(r.tree("d/Cargo.lock"), "version = 4\n\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\ndependencies = [\n \"sub\",\n]\n\n[[package]]\nname = \"sub\"\nversion = \"0.1.0\"\n").unwrap();
    std::fs::write(r.tree("d/src/helper.rs"), HELPER.replace("\"A\"", "{ assert_eq!((generated::G, OTHER), (5, 6)); sub::text() }") + "include!(concat!(env!(\"OUT_DIR\"), \"/generated.rs\"));\ninclude!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/src/other.rs\"));\n").unwrap();
    // A build script writes the real path of this worktree.
    std::fs::write(r.tree("d/build.rs"), "fn main() { let d = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/generated.rs\", format!(\"#[path = \\\"{d}/src/generated.rs\\\"] mod generated;\")).unwrap(); }\n").unwrap();
    std::fs::write(r.tree("d/src/generated.rs"), "pub const G: u32 = 5;\n").unwrap();
    std::fs::write(r.tree("d/src/other.rs"), "const OTHER: u32 = 6;\n").unwrap();
    for _ in 0..2 { r.check("b", "B", "note A"); r.check("c", "C", "note C"); r.check("d", "Dsub", "note A"); r.check("a", "A", "note A"); }
    assert_eq!(r.bases(), 1);
    // The base follows its own worktree, including what it had included and the manifest.
    std::fs::write(r.tree("a/src/helper.rs"), HELPER.replace("\"A\"", "\"A2\"")).unwrap();
    r.check("a", "A2", "note A");
    r.check("b", "B", "note A");
    std::fs::write(r.tree("a/note.txt"), "note A3\n").unwrap();
    r.check("a", "A2", "note A3");
    std::fs::write(r.tree("a/Cargo.toml"), std::fs::read_to_string(r.tree("a/Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    std::fs::write(r.tree("a/src/helper.rs"), HELPER.replace("\"A\"", "if cfg!(feature = \"x\") { \"X\" } else { \"?\" }")).unwrap();
    r.check("a", "X", "note A3");
}

#[test]
fn ends_like_a_process() {
    let r = Repo::new("ends");
    r.check("a", "A", "note A");
    let o = r.command(&["run", "--service", ".", "--", "abort"], &r.tree("a")).output().unwrap();
    assert_eq!(o.status.signal(), Some(6));
    let mut c = r.command(&["run", "--quiet", "--service", ".", "--", "signal"], &r.tree("a")).stdout(Stdio::piped()).spawn().unwrap();
    // Another program started in the meantime must not keep the output of the first one open.
    let (_w, lines) = r.watch("a");
    expect(&lines, "A");
    let mut out = BufReader::new(c.stdout.take().unwrap());
    let mut l = String::new();
    out.read_line(&mut l).unwrap();
    assert_eq!(l, "ready\n");
    unsafe { libc::kill(c.id() as i32, libc::SIGTERM); }
    assert_eq!(out.read_to_string(&mut l).unwrap(), 0);
    assert_eq!(c.wait().unwrap().signal(), Some(15));
}

#[test]
fn sessions_reload_on_their_own() {
    let r = Repo::new("reload");
    let (_a, a) = r.watch("a");
    expect(&a, "A");
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    let (b_child, b) = r.watch("b");
    expect(&b, "A");
    std::fs::write(r.tree("b/src/helper.rs"), HELPER.replace("\"A\"", "\"B\"")).unwrap();
    expect(&b, "B");
    while let Ok(l) = a.try_recv() { assert_ne!(l, "B"); }
    std::fs::write(r.tree("a/src/helper.rs"), HELPER.replace("\"A\"", "\"A2\"")).unwrap();
    expect(&a, "A2");
    // A new file, then a change that needs a restart.
    std::fs::write(r.tree("b/src/more.rs"), "pub const N: &str = \"more\";\n").unwrap();
    std::fs::write(r.tree("b/src/helper.rs"), HELPER.replace("\"A\"", "crate::more::N")).unwrap();
    std::fs::write(r.tree("b/src/main.rs"), MAIN.replace("mod helper;", "mod helper;\nmod more;")).unwrap();
    expect(&b, "more");
    std::fs::write(r.tree("b/note.txt"), "other\n").unwrap();
    std::fs::write(r.tree("b/src/helper.rs"), HELPER.replace("\"A\"", "\"after\"")).unwrap();
    expect(&b, "after");
    drop(b_child);
    assert_eq!(r.bases(), 1);
}

const FUTURES: &str = r#"
use std::{future::Future, pin::{Pin, pin}, task::{Context, Poll, Waker}};
mod helper;
pub struct Pause(bool);
impl Future for Pause { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
pub fn pause() -> Pause { Pause(false) }
async fn outside() -> String { let guard = [1u64; 4]; let t = helper::inside().await; format!("{t} {}", guard.iter().sum::<u64>()) }
// A running function keeps the futures it knows: `main` must not create any.
fn turn() {
    let mut f = pin!(outside());
    let t = loop { if let Poll::Ready(t) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { break t; } };
    println!("{t}");
}
fn main() {
    let repeat = std::env::args().nth(1).is_some_and(|a| a == "repeat");
    loop {
        turn();
        if !repeat { return; }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
"#;
/// A future contains those it awaits: its layout follows a body modified elsewhere, in the base as in a session.
#[test]
fn futures_follow_their_worktree() {
    let r = Repo::new("futures");
    let inner = |n: usize, t: &str| format!("pub async fn inside() -> String {{ let t = [7u64; {n}]; crate::pause().await; format!(\"{t} {{}}\", t.iter().sum::<u64>()) }}\n");
    std::fs::write(r.tree("a/src/main.rs"), FUTURES).unwrap();
    std::fs::write(r.tree("a/src/helper.rs"), inner(1, "A")).unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "futures"]);
    for t in ["b", "d"] { r.git(&["worktree", "add", "-q", "--detach", &format!("../{t}")]); }
    std::fs::write(r.tree("b/src/helper.rs"), inner(50, "B")).unwrap();
    // Here, the graph changes too.
    std::fs::write(r.tree("d/Cargo.toml"), std::fs::read_to_string(r.tree("a/Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    std::fs::write(r.tree("d/src/helper.rs"), inner(30, "D")).unwrap();
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--quiet", "--service", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
    };
    for _ in 0..2 { run("a", "A 7 4\n"); run("b", "B 350 4\n"); run("d", "D 210 4\n"); }
    for t in ["a", "b", "d"] {
        let (_c, l) = r.watch(t);
        expect(&l, match t { "a" => "A 7 4", "b" => "B 350 4", _ => "D 210 4" });
        std::thread::sleep(Duration::from_millis(500));
        std::fs::write(r.tree(t).join("src/helper.rs"), inner(100, "new")).unwrap();
        expect(&l, "new 700 4");
        std::fs::write(r.tree(t).join("src/helper.rs"), inner(2, "end")).unwrap();
        expect(&l, "end 14 4");
    }
    run("a", "end 14 4\n");
    assert_eq!(r.bases(), 1);
}

/// The base prepares code without the C libraries of the project: what it does not find, the session must find.
/// A worktree can also have lost a module that the base knows.
#[test]
fn prepared_code_leaves_c_to_the_session() {
    let r = Repo::new("c");
    let a = r.tree("a");
    std::fs::write(a.join("build.rs"), "use std::process::Command;\nfn main() {\n    let out = std::env::var(\"OUT_DIR\").unwrap();\n    assert!(Command::new(\"cc\").args([\"-c\", \"-fPIC\", \"-o\"]).arg(format!(\"{out}/triple.o\")).arg(\"triple.c\").status().unwrap().success());\n    assert!(Command::new(\"ar\").arg(\"crs\").args([format!(\"{out}/libtriple.a\"), format!(\"{out}/triple.o\")]).status().unwrap().success());\n    println!(\"cargo::rustc-link-search=native={out}\");\n    println!(\"cargo::rustc-link-lib=static=triple\");\n}\n").unwrap();
    std::fs::write(a.join("triple.c"), "int kao_triple(int x) { return x * 3; }\n").unwrap();
    std::fs::write(a.join("src/main.rs"), "mod helper;\nfn main() { println!(\"{}\", helper::compute(5)); }\n").unwrap();
    std::fs::write(a.join("src/helper.rs"), "mod more;\npub fn compute(x: i32) -> i32 { (more::OPS.f)(x) }\n").unwrap();
    std::fs::create_dir_all(a.join("src/helper")).unwrap();
    std::fs::write(a.join("src/helper/more.rs"), "pub struct Ops { pub f: fn(i32) -> i32 }\nunsafe extern \"C\" { fn kao_triple(x: i32) -> i32; }\nconst F: unsafe extern \"C\" fn(i32) -> i32 = kao_triple;\nfn call(x: i32) -> i32 { unsafe { F(x) } }\npub static OPS: Ops = Ops { f: call };\n").unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "c"]);
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    std::fs::remove_dir_all(r.tree("b/src/helper")).unwrap();
    std::fs::write(r.tree("b/src/helper.rs"), "pub struct Other(pub i32);\npub fn compute(x: i32) -> i32 { Other(x + 1).0 }\n").unwrap();
    std::fs::write(r.tree("b/Cargo.toml"), std::fs::read_to_string(a.join("Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--quiet", "--service", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
    };
    // The first program tells the base what it has to prepare; it does so when nothing is asked of it.
    for _ in 0..3 { run("a", "15\n"); std::thread::sleep(Duration::from_millis(1500)); run("b", "6\n"); }
    assert_eq!(r.bases(), 1);
}

/// Cargo gives a single output folder to the build scripts of all the worktrees, but each one keeps its generated code.
#[test]
fn each_worktree_keeps_its_generated_code() {
    let r = Repo::new("generated");
    let a = r.tree("a");
    std::fs::write(a.join("build.rs"), "fn main() {\n    println!(\"cargo::rerun-if-changed=source.txt\");\n    let n = std::fs::read_to_string(\"source.txt\").unwrap();\n    std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/made.rs\", format!(\"pub fn {}() -> &'static str {{ \\\"{0}\\\" }}\", n.trim())).unwrap();\n    std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/made.txt\", n).unwrap();\n}\n").unwrap();
    let main = |n: &str| format!("mod made {{ include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\")); }}\nfn main() {{ println!(\"{{}} {{}}\", made::{n}(), include_str!(concat!(env!(\"OUT_DIR\"), \"/made.txt\")).trim()); }}\n");
    let write = |t: &str, n: &str| { std::fs::write(r.tree(t).join("source.txt"), n).unwrap(); std::fs::write(r.tree(t).join("src/main.rs"), main(n)).unwrap(); };
    write("a", "first");
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "generated"]);
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    write("b", "second");
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--quiet", "--service", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
    };
    for _ in 0..2 { run("a", "first first\n"); run("b", "second second\n"); }
    assert_eq!(r.bases(), 1);
    // Nothing made the base think that it had changed.
    let log = std::fs::read_to_string(r.tree("cache/service.log")).unwrap_or_default();
    assert!(!log.contains("rror"), "{log}");
    write("a", "third");
    run("a", "third third\n");
    run("b", "second second\n");
}

/// A file included by the code differs from one worktree to another, or changes: it is a modification like any other.
#[test]
fn an_included_file_is_a_modification() {
    let r = Repo::new("included");
    let a = r.tree("a");
    std::fs::write(a.join("src/main.rs"), "mod helper;\nfn main() { println!(\"{} {}\", include_str!(\"../../a.txt\").trim().len(), helper::text()); }\n".replace("../../a.txt", "../note.txt")).unwrap();
    // The items of this block belong to a body that differs: they must not be asked for before it is read again.
    let helper = |n: u32| format!("pub fn text() -> u32 {{ {} trait Count {{ fn count(&self) -> u32; }} struct One(u32); impl Count for One {{ fn count(&self) -> u32 {{ self.0 + {n} }} }} let all: Vec<Box<dyn Count>> = vec![Box::new(One(1))]; all.iter().map(|c| c.count()).sum() }}\n", if n > 1 { "struct Before; let _ = Before;" } else { "" });
    std::fs::write(a.join("src/helper.rs"), helper(1)).unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "included"]);
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    std::fs::write(r.tree("b/note.txt"), "a longer note").unwrap();
    std::fs::write(r.tree("b/src/helper.rs"), helper(7)).unwrap();
    std::fs::write(r.tree("b/Cargo.toml"), std::fs::read_to_string(a.join("Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--service", "--no-check", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
    };
    for _ in 0..2 { run("a", "6 2\n"); std::thread::sleep(Duration::from_millis(1200)); run("b", "13 8\n"); }
    std::fs::write(a.join("note.txt"), "short").unwrap();
    run("a", "5 2\n");
    run("b", "13 8\n");
    assert_eq!(r.bases(), 1);
}

/// The base also prepares what is only called through a `dyn Trait`, and nothing but what a program has used.
#[test]
fn virtual_calls_are_prepared() {
    let r = Repo::new("virtual");
    let a = r.tree("a");
    std::fs::write(a.join("src/main.rs"), "trait Shape { fn area(&self) -> u64; fn name(&self) -> String { inner(self.area()) } }\nfn inner(n: u64) -> String { format!(\"<{n}>\") }\nstruct Sq(u64);\nimpl Shape for Sq { fn area(&self) -> u64 { side(self.0) } }\nfn side(n: u64) -> u64 { n * n }\nstruct Two<T>(T);\nimpl<T: Shape> Shape for Two<T> { fn area(&self) -> u64 { 2 * self.0.area() } }\nfn all() -> Vec<Box<dyn Shape>> { vec![Box::new(Sq(2)), Box::new(Two(Two(Sq(3))))] }\nfn main() { for s in all() { println!(\"{}\", s.name()); } }\n").unwrap();
    let run = || {
        let o = r.command(&["run", "--quiet", "--service", "."], &a).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), "<4>\n<36>\n", "{}", String::from_utf8_lossy(&o.stderr));
    };
    // The first program tells what it uses; the base prepares it once it is left alone.
    run();
    let end = Instant::now() + Duration::from_secs(60);
    let (have, wanted) = loop {
        let log = std::fs::read_to_string(r.tree("cache/service.log")).unwrap_or_default();
        if let Some(l) = log.lines().rfind(|l| l.contains(" functions already used")) {
            let n: Vec<u32> = l.split(" ready: ").nth(1).unwrap().split(|c: char| !c.is_ascii_digit()).filter_map(|n| n.parse().ok()).collect();
            break (n[0], n[1]);
        }
        assert!(Instant::now() < end, "{log}");
        std::thread::sleep(Duration::from_millis(50));
    };
    assert!(wanted > 100 && have * 100 >= wanted * 99, "{have} of {wanted}");
    run();
}

/// Same thing for a macro of the project, even if the files of this worktree are older than the last build.
#[test]
fn each_worktree_keeps_its_macros() {
    let r = Repo::new("macros");
    let a = r.tree("a");
    let kind = |t: &str, n: &str| std::fs::write(r.tree(t).join("kind/src/lib.rs"), format!("#[proc_macro] pub fn kind(_: proc_macro::TokenStream) -> proc_macro::TokenStream {{ \"\\\"{n}\\\"\".parse().unwrap() }}\n")).unwrap();
    std::fs::create_dir_all(a.join("kind/src")).unwrap();
    std::fs::write(a.join("kind/Cargo.toml"), "[package]\nname = \"kind\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\nproc-macro = true\n").unwrap();
    kind("a", "first");
    std::fs::write(a.join("Cargo.toml"), std::fs::read_to_string(a.join("Cargo.toml")).unwrap() + "members = [\"kind\"]\n[dependencies]\nkind = { path = \"kind\" }\n").unwrap();
    let _ = std::fs::remove_file(a.join("Cargo.lock"));
    std::fs::write(a.join("src/main.rs"), "fn main() { println!(\"{}\", kind::kind!()); }\n").unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "macros"]);
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    kind("b", "second");
    std::fs::write(r.tree("b/Cargo.toml"), std::fs::read_to_string(r.tree("b/Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--quiet", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
        let o = r.command(&["run", "--quiet", "--service", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "service: {}", String::from_utf8_lossy(&o.stderr));
    };
    for _ in 0..2 { run("a", "first\n"); run("b", "second\n"); }
}

const PARTS: &str = r##"
use std::fmt::Debug;
pub mod defs {
    pub type Id = u8;
    pub type Pair = (Id, Id);
    pub const fn size() -> usize { 3 }
    pub const COUNT: usize = size();
    pub struct Wide { pub a: u8, pub b: u32 }
    pub struct Guard;
    pub struct Tool;
    pub trait Speak { const LEN: usize = 2; type Out: super::Debug + Default; fn say(&self) -> &'static str { "default" } fn out(&self) -> Self::Out { Default::default() } }
    impl Speak for Tool { type Out = u8; const LEN: usize = 4; }
    #[macro_export] macro_rules! word { () => { "word" } }
    #[derive(PartialEq, PartialOrd)] pub struct Order { pub x: u8, pub y: u8 }
    pub static START: usize = size() * 10;
}
pub mod one { pub fn which() -> &'static str { "one" } }
pub mod two { pub fn which() -> &'static str { "two" } }
pub mod front { pub use crate::parts::one::which; }
pub mod many { pub fn extra() -> &'static str { "extra" } }
pub mod hidden {
    pub fn outer() -> impl Fn() -> usize { inner() }
    pub fn inner() -> impl Fn() -> usize { let a = 1u8; move || a as usize }
    pub async fn wait() -> usize { let a = [1u8; 4]; std::future::ready(()).await; a.len() }
}
pub mod boxes {
    pub struct Of<T>(pub T);
    impl Of<u8> { pub fn go8(&self) -> &'static str { "u8" } }
    impl Of<u16> { pub fn go16(&self) -> &'static str { "u16" } }
}
"##;
const USERS: &str = r##"
use crate::parts::{defs::{self, *}, front::which, hidden, boxes::Of};
use crate::parts::many::*;
struct Holder { id: Id, pair: Pair, room: [u8; COUNT] }
struct Bag<const N: usize> { a: [u8; N], b: [u8; COUNT * 2], c: [u8; <Tool as Speak>::LEN] }
fn sizes() -> String { let b = [0u8; COUNT + 1]; format!("{} {} {} {} {}", size_of::<Holder>(), size_of::<Wide>(), COUNT, size_of::<Bag<COUNT>>(), b.len()) }
fn plain() -> u32 { let w = Wide { a: 1, b: 2 }; w.a as u32 + w.b }
fn speak() -> String { format!("{} {:?}", Tool.say(), Tool.out()) }
fn guard() -> bool { let _g = Guard; std::mem::needs_drop::<Guard>() }
fn order() -> bool { Order { x: 1, y: 2 } < Order { x: 2, y: 1 } }
fn hide() -> String { let f = hidden::outer(); format!("{} {}", f(), size_of_val(&f)) }
fn later() -> String { let f = std::pin::pin!(hidden::wait()); format!("{:?}", Future::poll(f, &mut std::task::Context::from_waker(std::task::Waker::noop()))) }
fn shadow() -> &'static str { extra() }
fn boxed() -> String { format!("{} {}", Of(1u8).go8(), Of(1u16).go16()) }
#[track_caller] fn here() -> u32 { std::panic::Location::caller().line() }
fn place() -> u32 { here() }
fn beside() -> String { format!("{} {} {:?}", side::volume(), [0u8; side::SIDE].len(), side::twice(side::Unit(1))) }
fn joined() -> &'static str { concat!("v", env!("CARGO_PKG_VERSION"), "-", include_str!("../note.txt")) }
fn read() -> String { format!("{} {}", include_str!("../note.txt").trim(), env!("CARGO_PKG_VERSION")) }
pub fn all() -> String {
    let h = Holder { id: 1, pair: (1, 1), room: [0; COUNT] };
    let _ = (h.id, h.pair, h.room);
    [sizes(), plain().to_string(), speak(), guard().to_string(), order().to_string(), hide(), later(), shadow().into(), boxed(), which().into(), crate::word!().into(), defs::START.to_string(), place().to_string(), read(), beside(), joined().trim().into()].join("|")
}
"##;
const SIDE: &str = "pub const SIDE: usize = 2;\n#[derive(Debug, Clone, Copy)] pub struct Unit(pub u8);\npub fn twice<T: Copy>(t: T) -> (T, T) { (t, t) }\npub fn volume() -> &'static str { if cfg!(feature = \"loud\") { \"loud\" } else { \"quiet\" } }\n";
const FIRST: &str = "6 8 3 13 4|3|default 0|false|true|1 1|Ready(4)|extra|u8 u16|one|word|30|LINE|note A 0.1.0|quiet 2 (Unit(1), Unit(1))|v0.1.0-note A";
/// Worktree `a`, with what the changes will touch, and the result of its program.
fn parts(r: &Repo) -> (usize, String) {
    let a = r.tree("a");
    std::fs::write(a.join("src/main.rs"), "#[macro_use] mod parts;\nmod users;\nfn main() { loop { println!(\"{}\", users::all()); if std::env::args().len() == 1 { break; } std::thread::sleep(std::time::Duration::from_millis(20)); } }\n").unwrap();
    std::fs::write(a.join("src/parts.rs"), PARTS).unwrap();
    std::fs::write(a.join("src/users.rs"), USERS).unwrap();
    std::fs::create_dir_all(a.join("side/src")).unwrap();
    std::fs::write(a.join("side/Cargo.toml"), "[package]\nname = \"side\"\nversion = \"0.3.0\"\nedition = \"2024\"\n[features]\ndefault = []\nloud = []\n").unwrap();
    std::fs::write(a.join("side/src/lib.rs"), SIDE).unwrap();
    std::fs::write(a.join("Cargo.toml"), "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[dependencies]\nside = { path = \"side\" }\n").unwrap();
    std::fs::write(a.join("Cargo.lock"), "version = 4\n\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\ndependencies = [\n \"side\",\n]\n\n[[package]]\nname = \"side\"\nversion = \"0.3.0\"\n").unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "parts"]);
    let line = USERS.lines().position(|l| l.contains("fn place()")).unwrap() + 1;
    let first = FIRST.replace("LINE", &line.to_string());
    // The first run says what the program uses, the second prepares it.
    for _ in 0..2 {
        let o = r.command(&["run", "--no-check", "--service", "."], &a).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), first, "{}", String::from_utf8_lossy(&o.stderr));
    }
    (line, first)
}

/// What the base translated for one worktree serves another, except what depends on their differences, however far away.
#[test]
fn only_what_depends_on_a_change_is_translated_again() {
    let r = Repo::new("depend");
    let (line, first) = parts(&r);
    let run = |tree: &str| {
        let o = r.command(&["run", "--no-check", "--service", "."], &r.tree(tree)).env("KAO_CHECK", "1").output().unwrap();
        (String::from_utf8_lossy(&o.stdout).trim().to_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    // Each worktree: its changes, and the elements of the result that move.
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str, &'a str)], &'a [(usize, &'a str)]);
    let moved = (line + 2).to_string();
    let cases: &[Case] = &[
        ("nothing", &[], &[]),
        ("body", &[("src/parts.rs", "\"one\"", "\"uno\"")], &[(9, "uno")]),
        ("field", &[("src/parts.rs", "pub struct Wide", "#[repr(align(16))] pub struct Wide")], &[(0, "6 16 3 13 4")]),
        ("alias", &[("src/parts.rs", "type Id = u8", "type Id = u16")], &[(0, "10 8 3 13 4")]),
        ("length", &[("src/parts.rs", "usize { 3 }", "usize { 5 }")], &[(0, "8 8 5 19 6"), (11, "50")]),
        ("associated", &[("src/parts.rs", "LEN: usize = 4", "LEN: usize = 6")], &[(0, "6 8 3 15 4")]),
        ("type", &[("src/parts.rs", "type Out = u8;", "type Out = bool;")], &[(2, "default false")]),
        ("default", &[("src/parts.rs", "type Out = u8;", "type Out = u8; fn say(&self) -> &'static str { \"mine\" }")], &[(2, "mine 0")]),
        ("drop", &[("src/parts.rs", "pub struct Tool;", "pub struct Tool; impl Drop for Guard { fn drop(&mut self) {} }")], &[(3, "true")]),
        ("macro", &[("src/parts.rs", "=> { \"word\" }", "=> { \"verb\" }")], &[(10, "verb")]),
        ("fields", &[("src/parts.rs", "pub x: u8, pub y: u8", "pub y: u8, pub x: u8")], &[(4, "false")]),
        ("export", &[("src/parts.rs", "parts::one::which", "parts::two::which")], &[(9, "two")]),
        ("hidden", &[("src/parts.rs", "let a = 1u8;", "let a = 7u32;")], &[(5, "7 4")]),
        ("future", &[("src/parts.rs", "[1u8; 4]", "[1u8; 9]")], &[(6, "Ready(9)")]),
        ("glob", &[("src/users.rs", "struct Holder", "fn extra() -> &'static str { \"near\" }\nstruct Holder"), ("src/users.rs", "use crate::parts::many::*;\n", "use crate::parts::many::*; ")], &[(7, "near")]),
        ("method", &[("src/parts.rs", "pub struct Tool;", "pub struct Tool; impl Tool { pub fn say(&self) -> &'static str { \"own\" } }")], &[(2, "own 0")]),
        // rust-analyzer numbers these two implementations by their order.
        ("rank", &[("src/parts.rs", "impl Of<u8>", "impl Of<u32> { pub fn go8(&self) -> &'static str { \"u32\" } }\n    impl Of<u8>")], &[]),
        ("lines", &[("src/users.rs", "struct Holder", "\n\nstruct Holder")], &[(12, &moved)]),
        ("file", &[("note.txt", "note A", "note B")], &[(13, "note B 0.1.0"), (15, "v0.1.0-note B")]),
        ("beside", &[("side/src/lib.rs", "SIDE: usize = 2", "SIDE: usize = 9")], &[(14, "quiet 9 (Unit(1), Unit(1))")]),
        ("unit", &[("side/src/lib.rs", "struct Unit(pub u8)", "struct Unit(pub u64)")], &[]),
        ("feature", &[("side/Cargo.toml", "default = []", "default = [\"loud\"]")], &[(14, "loud 2 (Unit(1), Unit(1))")]),
        ("version", &[("Cargo.toml", "0.1.0", "0.2.0"), ("Cargo.lock", "0.1.0", "0.2.0")], &[(13, "note A 0.2.0"), (15, "v0.2.0-note A")]),
    ];
    for (name, _, _) in cases { r.git(&["worktree", "add", "-q", "--detach", &format!("../{name}")]); }
    // A few at a time: each control translates everything again.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let wrong: Vec<String> = std::thread::scope(|s| {
        let (next, run, first, r) = (&next, &run, &first, &r);
        let all: Vec<_> = (0..4).map(|_| s.spawn(move || {
            let mut wrong = vec![];
            while let Some((name, changes, results)) = cases.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                for (file, from, to) in *changes {
                    let p = r.tree(name).join(file);
                    let t = std::fs::read_to_string(&p).unwrap();
                    assert!(t.contains(from), "{name}: {from}");
                    std::fs::write(&p, t.replacen(from, to, 1)).unwrap();
                }
                let mut wanted: Vec<&str> = first.split('|').collect();
                for (i, v) in *results { wanted[*i] = v; }
                let (t, e) = run(name);
                let kept = e.lines().find_map(|l| l.strip_prefix("[kaochbuan] check: ")).unwrap_or("nothing kept");
                if t != wanted.join("|") || !(kept.ends_with(" 0 differences") || changes.is_empty()) { wrong.push(format!("{name}: {t}\n  wanted {}\n{e}", wanted.join("|"))); }
                // Almost everything comes from the standard library: a change must not cost all the code of the workspace.
                eprintln!("{name}: {kept}");
            }
            wrong
        })).collect();
        all.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The functions kept from the base are followed by the reloads of the session like those it translated.
#[test]
fn reloads_follow_what_was_kept() {
    let r = Repo::new("follow");
    let (_, first) = parts(&r);
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    let change = |file: &str, from: &str, to: &str| {
        let p = r.tree("b").join(file);
        let t = std::fs::read_to_string(&p).unwrap();
        assert!(t.contains(from), "{from}");
        std::fs::write(&p, t.replacen(from, to, 1)).unwrap();
    };
    change("src/parts.rs", "\"extra\"", "\"more\"");
    let mut wanted: Vec<String> = first.split('|').map(str::to_owned).collect();
    wanted[7] = "more".into();
    let (_b, b) = r.watch("b");
    expect(&b, &wanted.join("|"));
    for (file, from, to, n, v) in [
        ("src/parts.rs", "\"one\"", "\"uno\"", 9, "uno"),
        ("src/parts.rs", "let a = 1u8;", "let a = 7u8;", 5, "7 1"),
        ("src/parts.rs", "[1u8; 4]", "[1u8; 9]", 6, "Ready(9)"),
        ("side/src/lib.rs", "\"quiet\"", "\"silent\"", 14, "silent 2 (Unit(1), Unit(1))"),
        ("src/parts.rs", "=> { \"word\" }", "=> { \"verb\" }", 10, "verb"),
        ("src/parts.rs", "type Out = u8;", "type Out = bool;", 2, "default false"),
        ("src/parts.rs", "type Id = u8", "type Id = u16", 0, "10 8 3 13 4"),
    ] {
        change(file, from, to);
        wanted[n] = v.into();
        expect(&b, &wanted.join("|"));
    }
}
