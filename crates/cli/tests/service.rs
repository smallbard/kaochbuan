//! Programs started by the service: same behavior as without it, and worktrees that share a base.
mod common;

use std::{
    io::{BufRead, BufReader, Read, Write},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    sync::mpsc::Receiver,
    time::{Duration, Instant},
};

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
struct Repo {
    sample: Sample,
}
impl Drop for Repo {
    fn drop(&mut self) {
        let _ = self.command(&["stop"], &self.sample.dir).output();
    }
}
impl Repo {
    fn new(name: &str) -> Repo {
        let r = Repo {
            sample: Sample::new(
                &format!("service-{name}"),
                &[
                    ("a/Cargo.toml", &alone("sample", "")),
                    ("a/Cargo.lock", "version = 4\n\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\n"),
                    ("a/note.txt", "note A\n"),
                    ("a/src/main.rs", MAIN),
                    ("a/src/helper.rs", HELPER),
                ],
            ),
        };
        r.git(&["init", "-q"]);
        r.commit();
        r
    }
    fn commit(&self) {
        self.git(&["add", "."]);
        self.git(&[
            "-c",
            "user.name=sample",
            "-c",
            "user.email=sample@example.invalid",
            "commit",
            "-q",
            "-m",
            "sample",
        ]);
    }
    fn worktree(&self, n: &str) {
        self.git(&["worktree", "add", "-q", "--detach", &format!("../{n}")]);
    }
    fn write(&self, file: &str, text: impl AsRef<str>) {
        self.sample.write(file, text.as_ref());
    }
    /// Runs the program of a worktree, and checks what it prints.
    fn run(&self, tree: &str, options: &[&str], want: &str) {
        let o = self.command(&[&["run"], options, &["."]].concat(), &self.tree(tree)).output().unwrap();
        assert_eq!(text(&o.stdout), want, "{tree} {options:?}: {}", text(&o.stderr));
    }
    fn tree(&self, n: &str) -> PathBuf {
        self.sample.dir.join(n)
    }
    fn git(&self, a: &[&str]) {
        assert!(Command::new("git").args(a).current_dir(self.tree("a")).status().unwrap().success());
    }
    fn command(&self, a: &[&str], cwd: &Path) -> Command {
        let mut c = kaochbuan();
        c.args(a)
            .current_dir(if cwd.is_dir() { cwd } else { Path::new("/") })
            .env("KAO_CACHE", self.sample.dir.join("cache"))
            .env("KAO_IDLE", "60")
            .env("KAO_TRIAL", "yes");
        c
    }
    fn say(&self, tree: &str) -> (Output, String) {
        let mut c = self
            .command(&["run", "--quiet", "--service", ".", "--", "say"], &self.tree(tree))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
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
    fn bases(&self) -> usize {
        String::from_utf8_lossy(&self.command(&["list"], &self.sample.dir).output().unwrap().stdout)
            .lines()
            .filter(|l| l.contains(": base "))
            .count()
    }
    fn watch(&self, tree: &str) -> (Kill, Receiver<String>) {
        let (c, lines) =
            follow(&mut self.command(&["watch", "--no-check", "--service", ".", "--", "repeat"], &self.tree(tree)));
        (Kill(c), lines)
    }
}
struct Kill(Child);
impl Drop for Kill {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
fn expect(r: &Receiver<String>, what: &str) {
    let end = Instant::now() + Duration::from_secs(60);
    let mut last = String::new();
    while let Ok(l) = r.recv_timeout(end.saturating_duration_since(Instant::now())) {
        if l == what {
            return;
        }
        assert!(!l.contains("restarting") || l.contains("the layout of Holder"), "`{l}` while waiting for `{what}`");
        last = l;
    }
    panic!("`{what}` never appeared; last line: {last}");
}

#[test]
fn worktrees_share_one_base() {
    let r = Repo::new("shared");
    r.check("a", "A", "note A");
    r.worktree("b");
    r.worktree("c");
    // One more source and one more file: the worktree is a modification of the other.
    r.write(
        "b/src/helper.rs",
        HELPER.replace("\"A\"", "more::B").replace("pub fn place", "#[path = \"more.rs\"] mod more;\npub fn place"),
    );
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
    for _ in 0..2 {
        r.check("b", "B", "note A");
        r.check("c", "C", "note C");
        r.check("d", "Dsub", "note A");
        r.check("a", "A", "note A");
    }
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
    let mut c = r
        .command(&["run", "--quiet", "--service", ".", "--", "signal"], &r.tree("a"))
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    // Another program started in the meantime must not keep the output of the first one open.
    let (_w, lines) = r.watch("a");
    expect(&lines, "A");
    let mut out = BufReader::new(c.stdout.take().unwrap());
    let mut l = String::new();
    out.read_line(&mut l).unwrap();
    assert_eq!(l, "ready\n");
    unsafe {
        libc::kill(c.id() as i32, libc::SIGTERM);
    }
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
    while let Ok(l) = a.try_recv() {
        assert_ne!(l, "B");
    }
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
    let inner = |n: usize, t: &str| {
        format!(
            "pub async fn inside() -> String {{ let t = [7u64; {n}]; crate::pause().await; format!(\"{t} {{}}\", t.iter().sum::<u64>()) }}\n"
        )
    };
    r.write("a/src/main.rs", FUTURES);
    r.write("a/src/helper.rs", inner(1, "A"));
    r.commit();
    for t in ["b", "d"] {
        r.worktree(t);
    }
    r.write("b/src/helper.rs", inner(50, "B"));
    // Here, the graph changes too.
    append(&r.tree("d/Cargo.toml"), FEATURE);
    r.write("d/src/helper.rs", inner(30, "D"));
    let run = |t: &str, want: &str| r.run(t, &["--quiet", "--service"], want);
    for _ in 0..2 {
        run("a", "A 7 4\n");
        run("b", "B 350 4\n");
        run("d", "D 210 4\n");
    }
    for t in ["a", "b", "d"] {
        let (_c, l) = r.watch(t);
        expect(
            &l,
            match t {
                "a" => "A 7 4",
                "b" => "B 350 4",
                _ => "D 210 4",
            },
        );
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
    for _ in 0..3 {
        run("a", "15\n");
        std::thread::sleep(Duration::from_millis(1500));
        run("b", "6\n");
    }
    assert_eq!(r.bases(), 1);
}

/// Cargo gives a single output folder to the build scripts of all the worktrees, but each one keeps its generated code.
#[test]
fn each_worktree_keeps_its_generated_code() {
    let r = Repo::new("generated");
    r.write("a/build.rs", "fn main() {\n    println!(\"cargo::rerun-if-changed=source.txt\");\n    let n = std::fs::read_to_string(\"source.txt\").unwrap();\n    std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/made.rs\", format!(\"pub fn {}() -> &'static str {{ \\\"{0}\\\" }}\", n.trim())).unwrap();\n    std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/made.txt\", n).unwrap();\n}\n");
    let main = |n: &str| {
        format!(
            "mod made {{ include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\")); }}\nfn main() {{ println!(\"{{}} {{}}\", made::{n}(), include_str!(concat!(env!(\"OUT_DIR\"), \"/made.txt\")).trim()); }}\n"
        )
    };
    let write = |t: &str, n: &str| {
        r.write(&format!("{t}/source.txt"), n);
        r.write(&format!("{t}/src/main.rs"), main(n));
    };
    write("a", "first");
    r.commit();
    r.worktree("b");
    write("b", "second");
    let run = |t: &str, want: &str| r.run(t, &["--quiet", "--service"], want);
    for _ in 0..2 {
        run("a", "first first\n");
        run("b", "second second\n");
    }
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
    r.write(
        "a/src/main.rs",
        "mod helper;\nfn main() { println!(\"{} {}\", include_str!(\"../../a.txt\").trim().len(), helper::text()); }\n"
            .replace("../../a.txt", "../note.txt"),
    );
    // The items of this block belong to a body that differs: they must not be asked for before it is read again.
    let helper = |n: u32| {
        format!(
            "pub fn text() -> u32 {{ {} trait Count {{ fn count(&self) -> u32; }} struct One(u32); impl Count for One {{ fn count(&self) -> u32 {{ self.0 + {n} }} }} let all: Vec<Box<dyn Count>> = vec![Box::new(One(1))]; all.iter().map(|c| c.count()).sum() }}\n",
            if n > 1 { "struct Before; let _ = Before;" } else { "" }
        )
    };
    r.write("a/src/helper.rs", helper(1));
    r.commit();
    r.worktree("b");
    r.write("b/note.txt", "a longer note");
    r.write("b/src/helper.rs", helper(7));
    append(&r.tree("b/Cargo.toml"), FEATURE);
    let run = |t: &str, want: &str| r.run(t, &["--service", "--no-check"], want);
    for _ in 0..2 {
        run("a", "6 2\n");
        std::thread::sleep(Duration::from_millis(1200));
        run("b", "13 8\n");
    }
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
            let n: Vec<u32> = l
                .split(" ready: ")
                .nth(1)
                .unwrap()
                .split(|c: char| !c.is_ascii_digit())
                .filter_map(|n| n.parse().ok())
                .collect();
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
    let kind = |t: &str, n: &str| {
        r.write(&format!("{t}/kind/src/lib.rs"), format!("#[proc_macro] pub fn kind(_: proc_macro::TokenStream) -> proc_macro::TokenStream {{ \"\\\"{n}\\\"\".parse().unwrap() }}\n"));
    };
    r.write("a/kind/Cargo.toml", package("kind", "[lib]\nproc-macro = true\n"));
    kind("a", "first");
    append(&r.tree("a/Cargo.toml"), "members = [\"kind\"]\n[dependencies]\nkind = { path = \"kind\" }\n");
    let _ = std::fs::remove_file(a.join("Cargo.lock"));
    r.write("a/src/main.rs", "fn main() { println!(\"{}\", kind::kind!()); }\n");
    r.commit();
    r.worktree("b");
    kind("b", "second");
    append(&r.tree("b/Cargo.toml"), FEATURE);
    let run = |t: &str, want: &str| {
        r.run(t, &["--quiet"], want);
        r.run(t, &["--quiet", "--service"], want);
    };
    for _ in 0..2 {
        run("a", "first\n");
        run("b", "second\n");
    }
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
/// A block with its own items, that another text makes again.
macro_rules! shown { ($t:expr) => {{ static TEXT: (usize, &str) = ({ const FROM: usize = first(&[0, 1]); FROM }, $t); &TEXT.1[TEXT.0..] }} }
pub mod many { pub fn extra() -> &'static str { let f = move || shown!("extra"); f() }
    const fn first(n: &[usize]) -> usize { n[0] } }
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
fn place() -> String { format!("{} {} {}", here(), line!(), concat!("l", line!())) }
fn beside() -> String { format!("{} {} {:?}", side::volume(), [0u8; side::SIDE].len(), side::twice(side::Unit(1))) }
fn outside() -> String { use outer::Named; format!("{} {} {} {}", outer::volume(), outer::Tone.name(), upper::name(), upper::size()) }
fn joined() -> &'static str { concat!("v", env!("CARGO_PKG_VERSION"), "-", include_str!("../note.txt")) }
fn read() -> String { format!("{} {}", include_str!("../note.txt").trim(), env!("CARGO_PKG_VERSION")) }
// The identity of a type: kept code and new code must agree on it.
fn make() -> Box<dyn std::any::Any> { Box::new(Wide { a: 1, b: 2 }) }
pub fn all() -> String {
    let h = Holder { id: 1, pair: (1, 1), room: [0; COUNT] };
    let _ = (h.id, h.pair, h.room);
    [sizes(), plain().to_string(), speak(), guard().to_string(), order().to_string(), hide(), later(), shadow().into(), boxed(), which().into(), crate::word!().into(), defs::START.to_string(), place().to_string(), read(), beside(), joined().trim().into(), make().is::<Wide>().to_string(), outside()].join("|")
}
"##;
const SIDE: &str = "pub const SIDE: usize = 2;\n#[derive(Debug, Clone, Copy)] pub struct Unit(pub u8);\npub fn twice<T: Copy>(t: T) -> (T, T) { (t, t) }\npub fn volume() -> &'static str { if cfg!(feature = \"loud\") { \"loud\" } else { \"quiet\" } }\n";
/// Two dependencies that do not belong to the workspace, as if they came from a registry. The second uses the first.
const OUTER: &str = r#"
macro_rules! cfg_more { ($($item:item)*) => { $( #[cfg(feature = "more")] $item )* } }
cfg_more! { mod more; }
pub fn volume() -> &'static str { if cfg!(feature = "loud") { "LOUD" } else { "low" } }
pub struct Cell { #[cfg(feature = "wide")] pub pad: u64, pub v: u8 }
pub struct Tone;
pub trait Named { fn name(&self) -> &'static str { "plain" } }
impl Named for Tone {}
"#;
const MORE: &str = "impl crate::Tone { pub fn name(&self) -> &'static str { \"more\" } }\n";
const UPPER: &str = "pub struct Wrap(pub outer::Cell);\npub fn size() -> usize { size_of::<Wrap>() }\npub fn name() -> &'static str { use outer::Named; outer::Tone.name() }\n";
const FIRST: &str = "6 8 3 13 4|3|default 0|false|true|1 1|Ready(4)|extra|u8 u16|one|word|30|LINE|note A 0.1.0|quiet 2 (Unit(1), Unit(1))|v0.1.0-note A|true|low plain plain 1";
/// Worktree `a`, with what the changes will touch, and the result of its program.
fn parts(r: &Repo) -> (usize, String) {
    let a = r.tree("a");
    std::fs::write(a.join("src/main.rs"), "#[macro_use] mod parts;\nmod users;\nfn main() { loop { println!(\"{}\", users::all()); if std::env::args().len() == 1 { break; } std::thread::sleep(std::time::Duration::from_millis(20)); } }\n").unwrap();
    std::fs::write(a.join("src/parts.rs"), PARTS).unwrap();
    std::fs::write(a.join("src/users.rs"), USERS).unwrap();
    std::fs::create_dir_all(a.join("side/src")).unwrap();
    std::fs::write(
        a.join("side/Cargo.toml"),
        "[package]\nname = \"side\"\nversion = \"0.3.0\"\nedition = \"2024\"\n[features]\ndefault = []\nloud = []\n",
    )
    .unwrap();
    std::fs::write(a.join("side/src/lib.rs"), SIDE).unwrap();
    std::fs::write(a.join("Cargo.toml"), "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[dependencies]\nside = { path = \"side\" }\nouter = { version = \"0.1.0\", features = [] }\nupper = \"0.1.0\"\n").unwrap();
    let far = "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    std::fs::write(a.join("Cargo.lock"), format!("version = 4\n\n[[package]]\nname = \"outer\"\nversion = \"0.1.0\"\n{far}\n[[package]]\nname = \"sample\"\nversion = \"0.1.0\"\ndependencies = [\n \"outer\",\n \"side\",\n \"upper\",\n]\n\n[[package]]\nname = \"side\"\nversion = \"0.3.0\"\n\n[[package]]\nname = \"upper\"\nversion = \"0.1.0\"\n{far}dependencies = [\n \"outer\",\n]\n")).unwrap();
    // All the worktrees read the same copy, as in the cache of cargo.
    r.write(
        ".cargo/config.toml",
        "[source.crates-io]\nreplace-with = \"near\"\n[source.near]\ndirectory = \"registry\"\n",
    );
    for (name, more, text) in [
        ("outer", "[features]\nloud = []\nmore = []\nwide = []\n", OUTER),
        ("upper", "[dependencies]\nouter = \"0.1.0\"\n", UPPER),
    ] {
        r.write(&format!("registry/{name}/Cargo.toml"), package(name, more));
        r.write(&format!("registry/{name}/src/lib.rs"), text);
        r.write(&format!("registry/{name}/.cargo-checksum.json"), "{\"files\":{}}");
    }
    r.write("registry/outer/src/more.rs", MORE);
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=sample", "-c", "user.email=sample@example.invalid", "commit", "-q", "-m", "parts"]);
    let line = USERS.lines().position(|l| l.contains("fn place()")).unwrap() + 1;
    let first = FIRST.replace("LINE", &format!("{line} {line} l{line}"));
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
        let o =
            r.command(&["run", "--no-check", "--service", "."], &r.tree(tree)).env("KAO_CHECK", "1").output().unwrap();
        (String::from_utf8_lossy(&o.stdout).trim().to_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    // Each worktree: its changes, and the elements of the result that move.
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str, &'a str)], &'a [(usize, &'a str)]);
    let moved = format!("{0} {0} l{0}", line + 2);
    let cases: &[Case] = &[
        ("nothing", &[], &[]),
        ("body", &[("src/parts.rs", "\"one\"", "\"uno\"")], &[(9, "uno")]),
        ("field", &[("src/parts.rs", "pub struct Wide", "#[repr(align(16))] pub struct Wide")], &[(0, "6 16 3 13 4")]),
        ("alias", &[("src/parts.rs", "type Id = u8", "type Id = u16")], &[(0, "10 8 3 13 4")]),
        ("length", &[("src/parts.rs", "usize { 3 }", "usize { 5 }")], &[(0, "8 8 5 19 6"), (11, "50")]),
        ("associated", &[("src/parts.rs", "LEN: usize = 4", "LEN: usize = 6")], &[(0, "6 8 3 15 4")]),
        ("type", &[("src/parts.rs", "type Out = u8;", "type Out = bool;")], &[(2, "default false")]),
        (
            "default",
            &[("src/parts.rs", "type Out = u8;", "type Out = u8; fn say(&self) -> &'static str { \"mine\" }")],
            &[(2, "mine 0")],
        ),
        (
            "drop",
            &[("src/parts.rs", "pub struct Tool;", "pub struct Tool; impl Drop for Guard { fn drop(&mut self) {} }")],
            &[(3, "true")],
        ),
        ("macro", &[("src/parts.rs", "=> { \"word\" }", "=> { \"verb\" }")], &[(10, "verb")]),
        ("fields", &[("src/parts.rs", "pub x: u8, pub y: u8", "pub y: u8, pub x: u8")], &[(4, "false")]),
        ("export", &[("src/parts.rs", "parts::one::which", "parts::two::which")], &[(9, "two")]),
        ("hidden", &[("src/parts.rs", "let a = 1u8;", "let a = 7u32;")], &[(5, "7 4")]),
        ("future", &[("src/parts.rs", "[1u8; 4]", "[1u8; 9]")], &[(6, "Ready(9)")]),
        (
            "glob",
            &[
                ("src/users.rs", "struct Holder", "fn extra() -> &'static str { \"near\" }\nstruct Holder"),
                ("src/users.rs", "use crate::parts::many::*;\n", "use crate::parts::many::*; "),
            ],
            &[(7, "near")],
        ),
        (
            "method",
            &[(
                "src/parts.rs",
                "pub struct Tool;",
                "pub struct Tool; impl Tool { pub fn say(&self) -> &'static str { \"own\" } }",
            )],
            &[(2, "own 0")],
        ),
        // rust-analyzer numbers these two implementations by their order.
        (
            "rank",
            &[(
                "src/parts.rs",
                "impl Of<u8>",
                "impl Of<u32> { pub fn go8(&self) -> &'static str { \"u32\" } }\n    impl Of<u8>",
            )],
            &[],
        ),
        ("lines", &[("src/users.rs", "struct Holder", "\n\nstruct Holder")], &[(12, &moved)]),
        ("file", &[("note.txt", "note A", "note B")], &[(13, "note B 0.1.0"), (15, "v0.1.0-note B")]),
        ("beside", &[("side/src/lib.rs", "SIDE: usize = 2", "SIDE: usize = 9")], &[(14, "quiet 9 (Unit(1), Unit(1))")]),
        ("unit", &[("side/src/lib.rs", "struct Unit(pub u8)", "struct Unit(pub u64)")], &[]),
        (
            "feature",
            &[("side/Cargo.toml", "default = []", "default = [\"loud\"]")],
            &[(14, "loud 2 (Unit(1), Unit(1))")],
        ),
        ("option_body", &[("Cargo.toml", "features = []", "features = [\"loud\"]")], &[(17, "LOUD plain plain 1")]),
        ("option_method", &[("Cargo.toml", "features = []", "features = [\"more\"]")], &[(17, "low more more 1")]),
        ("option_field", &[("Cargo.toml", "features = []", "features = [\"wide\"]")], &[(17, "low plain plain 16")]),
        (
            "version",
            &[
                ("Cargo.toml", "0.1.0", "0.2.0"),
                ("Cargo.lock", "name = \"sample\"\nversion = \"0.1.0\"", "name = \"sample\"\nversion = \"0.2.0\""),
            ],
            &[(13, "note A 0.2.0"), (15, "v0.2.0-note A")],
        ),
    ];
    for (name, _, _) in cases {
        r.git(&["worktree", "add", "-q", "--detach", &format!("../{name}")]);
    }
    // A few at a time: each control translates everything again.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let wrong: Vec<String> = std::thread::scope(|s| {
        let (next, run, first, r) = (&next, &run, &first, &r);
        let all: Vec<_> = (0..4)
            .map(|_| {
                s.spawn(move || {
                    let mut wrong = vec![];
                    while let Some((name, changes, results)) =
                        cases.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                    {
                        for (file, from, to) in *changes {
                            let p = r.tree(name).join(file);
                            let t = std::fs::read_to_string(&p).unwrap();
                            assert!(t.contains(from), "{name}: {from}");
                            std::fs::write(&p, t.replacen(from, to, 1)).unwrap();
                        }
                        let mut wanted: Vec<&str> = first.split('|').collect();
                        for (i, v) in *results {
                            wanted[*i] = v;
                        }
                        let (t, e) = run(name);
                        let kept =
                            e.lines().find_map(|l| l.strip_prefix("[kaochbuan] check: ")).unwrap_or("nothing kept");
                        if t != wanted.join("|") || !(kept.ends_with(" 0 differences") || changes.is_empty()) {
                            wrong.push(format!("{name}: {t}\n  wanted {}\n{e}", wanted.join("|")));
                        }
                        // Almost everything comes from the standard library: a change must not cost all the code of the workspace.
                        eprintln!("{name}: {kept}");
                    }
                    wrong
                })
            })
            .collect();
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

/// A library, without any program: only its tests can start the base.
const TESTED: &str = r#"
pub fn name() -> &'static str { "A" }
#[test] fn right_name() { assert_eq!(name(), include_str!("../name.txt").trim()) }
#[test] fn right_folder() {
    let here = std::env::current_dir().unwrap();
    assert_eq!(std::env::var("CARGO_MANIFEST_DIR").unwrap(), here.to_str().unwrap());
    assert_eq!(env!("CARGO_MANIFEST_DIR"), here.to_str().unwrap());
    assert!(std::panic::Location::caller().file().starts_with(here.to_str().unwrap()) || !file!().starts_with('/'));
    assert_eq!(std::env::var("KAO_TRIAL").unwrap(), "yes");
}
"#;

/// What `cfg(test)` changes from one file to another: the code already translated for the program must not be used there.
const FLIP: &str = r#"
#[cfg(not(test))] pub(crate) use crate::one as chosen;
#[cfg(test)] pub(crate) use crate::two as chosen;
macro_rules! both { ($n:ident) => { #[cfg(test)] pub fn $n() -> u32 { 20 } #[cfg(not(test))] pub fn $n() -> u32 { 10 } } }
pub(crate) use both;
pub trait Size { fn size(&self) -> u32 { 100 } }
#[cfg(not(test))] impl Size for u8 {}
#[cfg(test)] impl Size for u8 { fn size(&self) -> u32 { 200 } }
pub struct Held { #[cfg(test)] pub more: [u64; 4], pub n: u32 }
impl Held { pub fn new() -> Held { Held { #[cfg(test)] more: [7; 4], n: 5 } } }
"#;
/// It never speaks of tests itself.
const USES: &str = r#"
use crate::flip::{Held, Size, both, chosen};
both!(made);
pub fn sum() -> u32 { chosen::n() + made() + 1u8.size() + held(&Held::new()) + same(4) }
fn held(h: &Held) -> u32 { h.n + size_of_val(h) as u32 }
pub fn same(n: u32) -> u32 { (0..n).map(|i| i * i).sum() }
"#;

/// Macros of another crate: only their expansion speaks of tests.
const MACROS: &str = r#"
#[macro_export] macro_rules! deep { () => {{ #[cfg(not(test))] let n = 0; #[cfg(test)] let n = 1000; n }} }
#[macro_export] macro_rules! outer { () => { $crate::deep!() } }
#[macro_export] macro_rules! extra { () => { #[cfg(test)] pub fn shadow() -> u32 { 5000 } } }
"#;
/// Each of these files has only one reason to change, that it does not write.
const ALONE: [(&str, &str); 7] = [
    ("calls", "pub fn called() -> u32 { macros::outer!() }\n"),
    ("one", "pub fn n() -> u32 { 1 }\n"),
    ("two", "pub fn n() -> u32 { 2 }\n"),
    ("names", "use crate::flip::chosen;\npub fn named() -> u32 { chosen::n() }\n"),
    ("plain", "pub fn shadow() -> u32 { 3000 }\n"),
    ("extra", "pub use crate::plain::*;\nmacros::extra!();\n"),
    ("shadow", "pub fn shadowed() -> u32 { crate::extra::shadow() }\n"),
];

#[test]
fn what_tests_change() {
    let r = Repo::new("flip");
    r.write("a/src/main.rs", "fn main() { println!(\"{:?}\", sample::all()) }\n");
    r.write("a/src/flip.rs", FLIP);
    r.write("a/src/uses.rs", USES);
    let manifest = std::fs::read_to_string(r.tree("a").join("Cargo.toml")).unwrap();
    r.write("a/Cargo.toml", format!("{manifest}\n[dependencies]\nmacros = {{ path = \"macros\" }}\n"));
    r.write("a/macros/Cargo.toml", "[package]\nname = \"macros\"\nedition = \"2024\"\n");
    r.write("a/macros/src/lib.rs", MACROS);
    for (n, t) in ALONE {
        r.write(&format!("a/src/{n}.rs"), t);
    }
    let lib = "pub mod calls;\npub mod extra;\npub mod flip;\npub mod names;\npub mod one;\npub mod two;\npub mod plain;\npub mod shadow;\npub mod uses;\n\
        pub fn all() -> [u32; 4] { [uses::sum(), calls::called(), names::named(), shadow::shadowed()] }\n\
        #[test] fn sum() { assert_eq!(all(), [281, 1000, 2, 5000]) }\n";
    r.write("a/src/lib.rs", lib);
    r.commit();
    r.worktree("b");
    r.write("b/src/uses.rs", USES.replace("i * i", "i * i + 0"));
    // 1 + 10 + 100 + 5 + 4 + 14: the base has the code of the program, then prepares that of the tests.
    for _ in 0..2 {
        r.run("a", &["--quiet", "--no-check", "--service"], "[134, 0, 1, 3000]\n");
        for tree in ["a", "b"] {
            let a = ["test", "--service", "--no-check", "--lib"];
            let o = r.command(&a, &r.tree(tree)).env("KAO_CHECK", "1").output().unwrap();
            let e = text(&o.stderr);
            assert!(o.status.success() && e.contains(" 0 differences"), "{tree}: {e}{}", text(&o.stdout));
        }
        // A change: the base prepares again before it answers.
        r.write("a/src/lib.rs", format!("{lib}pub fn more() {{}}\n"));
    }
    assert_eq!(r.bases(), 1);
}

#[test]
fn tests_of_worktrees() {
    let r = Repo::new("tests");
    r.git(&["rm", "-q", "-r", "src"]);
    r.write("a/src/lib.rs", TESTED);
    r.write("a/name.txt", "A\n");
    r.write("a/tests/api.rs", "#[test] fn outside() { assert!(!sample::name().is_empty()) }\n");
    r.commit();
    r.worktree("b");
    r.write("b/src/lib.rs", TESTED.replace("{ \"A\" }", "{ \"B\" }"));
    r.write("b/name.txt", "B\n");
    // Another target, that the base does not have.
    r.write("b/tests/more.rs", "#[test] fn more() { assert_eq!(sample::name(), \"B\") }\n");
    let run = |tree: &str, more: &[&str]| {
        let o = r.command(&[&["test", "--service", "--no-check"], more].concat(), &r.tree(tree)).output().unwrap();
        let mut v: Vec<String> = text(&o.stdout)
            .lines()
            .filter(|l| l.starts_with("test ") && l.contains(" ... "))
            .map(str::to_owned)
            .collect();
        v.sort();
        (v.join("\n"), o.status.code(), text(&o.stderr).into_owned())
    };
    for _ in 0..2 {
        let (got, code, err) = run("a", &[]);
        assert_eq!(got, "test outside ... ok\ntest right_folder ... ok\ntest right_name ... ok", "{err}");
        assert_eq!(code, Some(0));
        let (got, code, err) = run("b", &[]);
        assert_eq!(
            got, "test more ... ok\ntest outside ... ok\ntest right_folder ... ok\ntest right_name ... ok",
            "{err}"
        );
        assert_eq!(code, Some(0));
    }
    let (_, code, err) = run("a", &["-p", "nowhere"]);
    assert!(code == Some(1) && err.contains("no package `nowhere`"), "{err}");
    // A program asked for later comes from the same base.
    r.write("a/src/main.rs", "fn main() { println!(\"{}\", sample::name()) }\n");
    r.run("a", &["--quiet", "--no-check", "--service"], "A\n");
    assert_eq!(run("a", &["--lib", "right_name"]).1, Some(0));
    assert_eq!(r.bases(), 1);
}

#[test]
fn watched_tests_of_worktrees() {
    let r = Repo::new("watched");
    r.write("a/src/lib.rs", TESTED);
    r.write("a/name.txt", "A\n");
    r.commit();
    r.worktree("b");
    let watch = |tree: &str| {
        let (c, lines) =
            follow(&mut r.command(&["test", "--lib", "--service", "--watch", "--no-check"], &r.tree(tree)));
        (Kill(c), lines)
    };
    let until = |lines: &Receiver<String>, what: &str| {
        let mut all = String::new();
        loop {
            match lines.recv_timeout(Duration::from_secs(60)) {
                Ok(l) if l.contains(what) => return all,
                Ok(l) => all += &format!("{l}\n"),
                Err(e) => panic!("no `{what}`: {e}\n{all}"),
            }
        }
    };
    let (_a, a) = watch("a");
    until(&a, ": ok, in");
    let (b_child, b) = watch("b");
    until(&b, ": ok, in");
    r.write("b/src/lib.rs", TESTED.replace("{ \"A\" }", "{ \"B\" }"));
    until(&b, ": failed, in");
    r.write("b/src/lib.rs", TESTED);
    until(&b, ": ok, in");
    // What needs a new start: the client asks for the tests again.
    append(&r.tree("b/Cargo.toml"), FEATURE);
    r.write("b/src/lib.rs", TESTED.replace("{ \"A\" }", "{ if cfg!(feature = \"x\") { \"X\" } else { \"A\" } }"));
    assert!(until(&b, ": failed, in").contains("restarting"));
    // Nothing of that reached the other one.
    assert!(a.try_recv().is_err());
    // The end of the client is that of all its processes: the base then has a single session.
    drop(b_child);
    let sessions = || {
        let o = r.command(&["list"], &r.sample.dir).output().unwrap();
        text(&o.stdout).lines().filter(|l| l.contains("program ")).count()
    };
    let end = Instant::now() + Duration::from_secs(20);
    while sessions() != 1 {
        assert!(Instant::now() < end, "the session did not end");
        std::thread::sleep(Duration::from_millis(50));
    }
    r.write("a/src/lib.rs", TESTED.replace("{ \"A\" }", "{ \"A2\" }"));
    until(&a, ": failed, in");
}
