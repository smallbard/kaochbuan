//! Programs started by the service: same behavior as without it, and worktrees that share a base.
mod common;

use std::{io::{BufRead, BufReader, Read, Write}, os::unix::process::ExitStatusExt, path::{Path, PathBuf}, process::{Child, Command, Output, Stdio}, sync::mpsc::Receiver, time::{Duration, Instant}};

use common::{Sample, alone, append, follow, kaochbuan, package, text};

const FEATURE: &str = "[features]\ndefault = [\"x\"]\nx = []\n";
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
struct Repo { sample: Sample }
impl Drop for Repo { fn drop(&mut self) { let _ = self.command(&["stop"], &self.sample.dir).output(); } }
impl Repo {
    fn new(name: &str) -> Repo {
        let r = Repo { sample: Sample::new(&format!("service-{name}"), &[
            ("a/Cargo.toml", &alone("sample", "")), ("a/Cargo.lock", "version = 4\n\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\n"),
            ("a/note.txt", "note A\n"), ("a/src/main.rs", MAIN), ("a/src/helper.rs", HELPER),
        ]) };
        r.git(&["init", "-q"]);
        r.commit();
        r
    }
    fn commit(&self) {
        self.git(&["add", "."]);
        self.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "sample"]);
    }
    fn worktree(&self, n: &str) { self.git(&["worktree", "add", "-q", "--detach", &format!("../{n}")]); }
    fn write(&self, file: &str, text: impl AsRef<str>) { self.sample.write(file, text.as_ref()); }
    /// Runs the program of a worktree, and checks what it prints.
    fn run(&self, tree: &str, options: &[&str], want: &str) {
        let o = self.command(&[&["run"], options, &["."]].concat(), &self.tree(tree)).output().unwrap();
        assert_eq!(text(&o.stdout), want, "{tree} {options:?}: {}", text(&o.stderr));
    }
    fn tree(&self, n: &str) -> PathBuf { self.sample.dir.join(n) }
    fn git(&self, a: &[&str]) { assert!(Command::new("git").args(a).current_dir(self.tree("a")).status().unwrap().success()); }
    fn command(&self, a: &[&str], cwd: &Path) -> Command {
        let mut c = kaochbuan();
        c.args(a).current_dir(if cwd.is_dir() { cwd } else { Path::new("/") }).env("KAO_CACHE", self.sample.dir.join("cache")).env("KAO_IDLE", "60").env("KAO_TRIAL", "yes");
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
    fn bases(&self) -> usize { String::from_utf8_lossy(&self.command(&["list"], &self.sample.dir).output().unwrap().stdout).lines().filter(|l| l.contains(": base ")).count() }
    fn watch(&self, tree: &str) -> (Kill, Receiver<String>) {
        let (c, lines) = follow(&mut self.command(&["watch", "--no-check", "--service", ".", "--", "repeat"], &self.tree(tree)));
        (Kill(c), lines)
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
    r.worktree("b");
    r.worktree("c");
    // One more source and one more file: the worktree is a modification of the other.
    r.write("b/src/helper.rs", HELPER.replace("\"A\"", "more::B").replace("pub fn place", "#[path = \"more.rs\"] mod more;\npub fn place"));
    r.write("b/src/more.rs", "pub const B: &str = \"B\";\n");
    // A different included file: the whole project is reloaded.
    r.write("c/note.txt", "note C\n");
    r.write("c/src/helper.rs", HELPER.replace("\"A\"", "\"C\""));
    // Another manifest, one more local dependency and a macro: the graph changes, not the identity of the files.
    r.worktree("d");
    r.write("d/sub/Cargo.toml", package("sub", ""));
    r.write("d/sub/src/lib.rs", "pub fn text() -> &'static str { concat!(\"D\", env!(\"CARGO_PKG_NAME\")) }\n");
    append(&r.tree("d/Cargo.toml"), "[dependencies]\nsub = { path = \"sub\" }\n");
    r.write("d/Cargo.lock", "version = 4\n\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\ndependencies = [\n \"sub\",\n]\n\n[[package]]\nname = \"sub\"\nversion = \"0.1.0\"\n");
    r.write("d/src/helper.rs", HELPER.replace("\"A\"", "{ assert_eq!((generated::G, OTHER), (5, 6)); sub::text() }") + "include!(concat!(env!(\"OUT_DIR\"), \"/generated.rs\"));\ninclude!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/src/other.rs\"));\n");
    // A build script writes the real path of this worktree.
    r.write("d/build.rs", "fn main() { let d = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/generated.rs\", format!(\"#[path = \\\"{d}/src/generated.rs\\\"] mod generated;\")).unwrap(); }\n");
    r.write("d/src/generated.rs", "pub const G: u32 = 5;\n");
    r.write("d/src/other.rs", "const OTHER: u32 = 6;\n");
    for _ in 0..2 { r.check("b", "B", "note A"); r.check("c", "C", "note C"); r.check("d", "Dsub", "note A"); r.check("a", "A", "note A"); }
    assert_eq!(r.bases(), 1);
    // The base follows its own worktree, including what it had included and the manifest.
    r.write("a/src/helper.rs", HELPER.replace("\"A\"", "\"A2\""));
    r.check("a", "A2", "note A");
    r.check("b", "B", "note A");
    r.write("a/note.txt", "note A3\n");
    r.check("a", "A2", "note A3");
    append(&r.tree("a/Cargo.toml"), FEATURE);
    r.write("a/src/helper.rs", HELPER.replace("\"A\"", "if cfg!(feature = \"x\") { \"X\" } else { \"?\" }"));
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
    r.worktree("b");
    let (b_child, b) = r.watch("b");
    expect(&b, "A");
    r.write("b/src/helper.rs", HELPER.replace("\"A\"", "\"B\""));
    expect(&b, "B");
    while let Ok(l) = a.try_recv() { assert_ne!(l, "B"); }
    r.write("a/src/helper.rs", HELPER.replace("\"A\"", "\"A2\""));
    expect(&a, "A2");
    // A new file, then a change that needs a restart.
    r.write("b/src/more.rs", "pub const N: &str = \"more\";\n");
    r.write("b/src/helper.rs", HELPER.replace("\"A\"", "crate::more::N"));
    r.write("b/src/main.rs", MAIN.replace("mod helper;", "mod helper;\nmod more;"));
    expect(&b, "more");
    r.write("b/note.txt", "other\n");
    r.write("b/src/helper.rs", HELPER.replace("\"A\"", "\"after\""));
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
    r.write("a/src/main.rs", FUTURES);
    r.write("a/src/helper.rs", inner(1, "A"));
    r.commit();
    for t in ["b", "d"] { r.worktree(t); }
    r.write("b/src/helper.rs", inner(50, "B"));
    // Here, the graph changes too.
    append(&r.tree("d/Cargo.toml"), FEATURE);
    r.write("d/src/helper.rs", inner(30, "D"));
    let run = |t: &str, want: &str| r.run(t, &["--quiet", "--service"], want);
    for _ in 0..2 { run("a", "A 7 4\n"); run("b", "B 350 4\n"); run("d", "D 210 4\n"); }
    for t in ["a", "b", "d"] {
        let (_c, l) = r.watch(t);
        expect(&l, match t { "a" => "A 7 4", "b" => "B 350 4", _ => "D 210 4" });
        std::thread::sleep(Duration::from_millis(500));
        r.write(&format!("{t}/src/helper.rs"), inner(100, "new"));
        expect(&l, "new 700 4");
        r.write(&format!("{t}/src/helper.rs"), inner(2, "end"));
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
    r.write("a/build.rs", "use std::process::Command;\nfn main() {\n    let out = std::env::var(\"OUT_DIR\").unwrap();\n    assert!(Command::new(\"cc\").args([\"-c\", \"-fPIC\", \"-o\"]).arg(format!(\"{out}/triple.o\")).arg(\"triple.c\").status().unwrap().success());\n    assert!(Command::new(\"ar\").arg(\"crs\").args([format!(\"{out}/libtriple.a\"), format!(\"{out}/triple.o\")]).status().unwrap().success());\n    println!(\"cargo::rustc-link-search=native={out}\");\n    println!(\"cargo::rustc-link-lib=static=triple\");\n}\n");
    r.write("a/triple.c", "int kao_triple(int x) { return x * 3; }\n");
    r.write("a/src/main.rs", "mod helper;\nfn main() { println!(\"{}\", helper::compute(5)); }\n");
    r.write("a/src/helper.rs", "mod more;\npub fn compute(x: i32) -> i32 { (more::OPS.f)(x) }\n");
    r.write("a/src/helper/more.rs", "pub struct Ops { pub f: fn(i32) -> i32 }\nunsafe extern \"C\" { fn kao_triple(x: i32) -> i32; }\nconst F: unsafe extern \"C\" fn(i32) -> i32 = kao_triple;\nfn call(x: i32) -> i32 { unsafe { F(x) } }\npub static OPS: Ops = Ops { f: call };\n");
    r.commit();
    r.worktree("b");
    std::fs::remove_dir_all(r.tree("b/src/helper")).unwrap();
    r.write("b/src/helper.rs", "pub struct Other(pub i32);\npub fn compute(x: i32) -> i32 { Other(x + 1).0 }\n");
    append(&r.tree("b/Cargo.toml"), FEATURE);
    let run = |t: &str, want: &str| r.run(t, &["--quiet", "--service"], want);
    // The first program tells the base what it has to prepare; it does so when nothing is asked of it.
    for _ in 0..3 { run("a", "15\n"); std::thread::sleep(Duration::from_millis(1500)); run("b", "6\n"); }
    assert_eq!(r.bases(), 1);
}

/// Cargo gives a single output folder to the build scripts of all the worktrees, but each one keeps its generated code.
#[test]
fn each_worktree_keeps_its_generated_code() {
    let r = Repo::new("generated");
    r.write("a/build.rs", "fn main() {\n    println!(\"cargo::rerun-if-changed=source.txt\");\n    let n = std::fs::read_to_string(\"source.txt\").unwrap();\n    std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/made.rs\", format!(\"pub fn {}() -> &'static str {{ \\\"{0}\\\" }}\", n.trim())).unwrap();\n    std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/made.txt\", n).unwrap();\n}\n");
    let main = |n: &str| format!("mod made {{ include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\")); }}\nfn main() {{ println!(\"{{}} {{}}\", made::{n}(), include_str!(concat!(env!(\"OUT_DIR\"), \"/made.txt\")).trim()); }}\n");
    let write = |t: &str, n: &str| { r.write(&format!("{t}/source.txt"), n); r.write(&format!("{t}/src/main.rs"), main(n)); };
    write("a", "first");
    r.commit();
    r.worktree("b");
    write("b", "second");
    let run = |t: &str, want: &str| r.run(t, &["--quiet", "--service"], want);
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
    r.write("a/src/main.rs", "mod helper;\nfn main() { println!(\"{} {}\", include_str!(\"../../a.txt\").trim().len(), helper::text()); }\n".replace("../../a.txt", "../note.txt"));
    // The items of this block belong to a body that differs: they must not be asked for before it is read again.
    let helper = |n: u32| format!("pub fn text() -> u32 {{ {} trait Count {{ fn count(&self) -> u32; }} struct One(u32); impl Count for One {{ fn count(&self) -> u32 {{ self.0 + {n} }} }} let all: Vec<Box<dyn Count>> = vec![Box::new(One(1))]; all.iter().map(|c| c.count()).sum() }}\n", if n > 1 { "struct Before; let _ = Before;" } else { "" });
    r.write("a/src/helper.rs", helper(1));
    r.commit();
    r.worktree("b");
    r.write("b/note.txt", "a longer note");
    r.write("b/src/helper.rs", helper(7));
    append(&r.tree("b/Cargo.toml"), FEATURE);
    let run = |t: &str, want: &str| r.run(t, &["--service", "--no-check"], want);
    for _ in 0..2 { run("a", "6 2\n"); std::thread::sleep(Duration::from_millis(1200)); run("b", "13 8\n"); }
    r.write("a/note.txt", "short");
    run("a", "5 2\n");
    run("b", "13 8\n");
    assert_eq!(r.bases(), 1);
}

/// The base also prepares what is only called through a `dyn Trait`, and nothing but what a program has used.
#[test]
fn virtual_calls_are_prepared() {
    let r = Repo::new("virtual");
    r.write("a/src/main.rs", "trait Shape { fn area(&self) -> u64; fn name(&self) -> String { inner(self.area()) } }\nfn inner(n: u64) -> String { format!(\"<{n}>\") }\nstruct Sq(u64);\nimpl Shape for Sq { fn area(&self) -> u64 { side(self.0) } }\nfn side(n: u64) -> u64 { n * n }\nstruct Two<T>(T);\nimpl<T: Shape> Shape for Two<T> { fn area(&self) -> u64 { 2 * self.0.area() } }\nfn all() -> Vec<Box<dyn Shape>> { vec![Box::new(Sq(2)), Box::new(Two(Two(Sq(3))))] }\nfn main() { for s in all() { println!(\"{}\", s.name()); } }\n");
    let run = || r.run("a", &["--quiet", "--service"], "<4>\n<36>\n");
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
    let kind = |t: &str, n: &str| r.write(&format!("{t}/kind/src/lib.rs"), format!("#[proc_macro] pub fn kind(_: proc_macro::TokenStream) -> proc_macro::TokenStream {{ \"\\\"{n}\\\"\".parse().unwrap() }}\n"));
    r.write("a/kind/Cargo.toml", package("kind", "[lib]\nproc-macro = true\n"));
    kind("a", "first");
    append(&r.tree("a/Cargo.toml"), "members = [\"kind\"]\n[dependencies]\nkind = { path = \"kind\" }\n");
    let _ = std::fs::remove_file(a.join("Cargo.lock"));
    r.write("a/src/main.rs", "fn main() { println!(\"{}\", kind::kind!()); }\n");
    r.commit();
    r.worktree("b");
    kind("b", "second");
    append(&r.tree("b/Cargo.toml"), FEATURE);
    let run = |t: &str, want: &str| { r.run(t, &["--quiet"], want); r.run(t, &["--quiet", "--service"], want); };
    for _ in 0..2 { run("a", "first\n"); run("b", "second\n"); }
}
