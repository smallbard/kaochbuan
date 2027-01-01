//! Reloading a running program, rule by rule (see the table of ADR 0001).
mod common;

use std::{
    process::{Child, Stdio},
    sync::mpsc::Receiver,
    time::{Duration, Instant},
};

use common::{Sample, follow};

const MAIN: &str = r#"
mod game;
fn main() {
    let mut state = game::State { n: 0 };
    let f: Box<dyn Fn(u32) -> u32> = game::closure(5);
    loop {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| game::turn(&mut state)));
        println!("{} f={}", r.unwrap_or("panicked".into()), f(1));
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
"#;
const GAME: &str = r#"
pub struct State { pub n: u32 }
const STEP: u32 = 1;
pub fn closure(k: u32) -> Box<dyn Fn(u32) -> u32> { Box::new(move |x| x * k) }
pub fn turn(e: &mut State) -> String { e.n += STEP; suffix(e.n) }
fn suffix(n: u32) -> String { format!("v1 {}", n * 0) }
"#;

struct Live {
    sample: Sample,
    child: Child,
    lines: Receiver<String>,
}
impl Drop for Live {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Live {
    fn start(name: &str, main: &str, game: &str) -> Live {
        let sample = Sample::program(&format!("reload-{name}"), main);
        sample.write("src/game.rs", game);
        let (child, lines) = follow(&mut sample.kaochbuan(&["watch", "--no-check"]));
        Live { sample, child, lines }
    }
    fn expect(&self, what: &str) {
        let end = Instant::now() + Duration::from_secs(60);
        let mut seen = vec![];
        while let Ok(l) = self.lines.recv_timeout(end.saturating_duration_since(Instant::now())) {
            if l.contains(what) {
                return;
            }
            assert!(
                !l.contains("restarting") || what.contains("v6 9") || what.starts_with("restarting"),
                "`{l}` while waiting for `{what}`"
            );
            if std::env::var_os("KAO_TEST_LOG").is_some() {
                eprintln!("{l}");
            }
            seen.push(l);
        }
        panic!("`{what}` never appeared; last lines: {:#?}", &seen[seen.len().saturating_sub(8)..]);
    }
    fn save(&self, text: &str) {
        self.write("game.rs", text);
    }
    fn write(&self, file: &str, text: &str) {
        self.sample.write(&format!("src/{file}"), text);
    }
}

#[test]
fn every_rule_of_the_table() {
    let p = Live::start("rules", MAIN, GAME);
    p.expect("v1 0 f=5");
    // Body.
    let mut s = GAME.replace("v1", "v2");
    p.save(&s);
    p.expect("v2 0 f=5");
    // Signature, with the caller.
    s = s
        .replace("fn suffix(n: u32)", "fn suffix(n: u64)")
        .replace("suffix(e.n)", "suffix(e.n as u64)")
        .replace("v2", "v3");
    p.save(&s);
    p.expect("v3 0 f=5");
    // Constant.
    s = s.replace("STEP: u32 = 1", "STEP: u32 = 0").replace("n * 0", "{ let _ = n; STEP + 7 }");
    p.save(&s);
    p.expect("v3 7 f=5");
    s = s.replace("STEP: u32 = 0", "STEP: u32 = 2");
    p.save(&s);
    p.expect("v3 9 f=5");
    // The existing closure keeps its code and its captures.
    s = s.replace("move |x| x * k", "{ let z = 1u64; move |x| x + k + z as u32 }").replace("v3", "v4");
    p.save(&s);
    p.expect("v4 9 f=5");
    // A type error panics at the call, a syntax error leaves the previous version.
    p.save(&s.replace("format!(", "n.missing("));
    p.expect("panicked f=5");
    p.save("fn f( {");
    p.expect("the previous version keeps running");
    p.expect("panicked f=5");
    p.save(&s.replace("v4", "v5"));
    p.expect("v5 9 f=5");
    // A modified type restarts the program, which then takes the new closure.
    p.save(&s.replace("pub n: u32", "pub n: u32, pub m: Option<u8>").replace("v4", "v6"));
    p.expect("restarting: type State changed");
    std::fs::write(p.sample.dir.join("src/main.rs"), MAIN.replace("n: 0", "n: 0, m: None")).unwrap();
    p.expect("v6 9 f=7");
}

/// Counts its turns: a restart would set it back to zero.
const TURNS: &str = r#"
mod game;
fn main() { for n in 0.. { println!("{} {}", std::panic::catch_unwind(game::turn).unwrap_or("panicked".into()), if n > 20 { "late" } else { "early" }); std::thread::sleep(std::time::Duration::from_millis(20)); } }
"#;

#[test]
fn functions_come_and_go() {
    let base = r#"
pub mod inside { pub fn g() -> u32 { 4 } }
struct S;
trait T { fn t(&self) -> u32 { 1 } }
impl S { fn a(&self) -> u32 { 1 } fn b(&self) -> u32 { 2 } }
impl T for S { fn t(&self) -> u32 { 3 } }
const fn k() -> u32 { 5 }
macro_rules! made { ($n:ident) => { fn $n() -> u32 { 6 } } }
made!(m);
// Many drop flags: its IL must be the same at each translation.
fn witness(c: bool) -> usize { let (a, b, d) = ((String::new(), String::new()), (vec![1], Some(String::new())), Box::new((String::new(), vec![0]))); if c { drop(a.1); drop(b.0); drop(d.1); } else { drop(a.0); drop(b.1); drop(d.0); } 0 }
pub fn turn() -> String { witness(true); fn inner() -> u32 { 7 } let d: &dyn T = &S; suffix(&[inside::g(), S.a(), S.b(), d.t(), k(), m(), inner()]) }
fn suffix(n: &[u32]) -> String { let f = |x: &u32| x + 0; format!("v1 {:?}", n.iter().map(f).collect::<Vec<_>>()) }
"#;
    let p = Live::start("functions", TURNS, base);
    p.expect("v1 [4, 1, 2, 3, 5, 6, 7] late");
    // Renamed along with its caller, closure included.
    let mut s = base.replace("suffix", "other").replace("v1", "v2");
    p.save(&s);
    p.expect("): turn");
    p.expect("v2 [4, 1, 2, 3, 5, 6, 7] late");
    // Methods, module, constant, macro and inner function.
    for (from, to, seen) in [
        ("S.a()", "S.c()", "v3 ["),
        ("inside", "outside", "v4 ["),
        ("k()", "kk()", "v5 ["),
        ("(m)", "(mm)", "v6 ["),
        ("inner", "local", "v7 ["),
    ] {
        s = s
            .replace(from, to)
            .replace("fn a(", if from == "S.a()" { "fn c(" } else { "fn a(" })
            .replace(" m()", if from == "(m)" { " mm()" } else { " m()" });
        let old = format!("v{}", seen[1..2].parse::<u32>().unwrap() - 1);
        s = s.replace(&old, &seen[..2]);
        p.save(&s);
        p.expect(&format!("{seen}4, 1, 2, 3, 5, 6, 7] late"));
    }
    // A removed trait method gives way to the default one.
    s = s.replace("impl T for S { fn t(&self) -> u32 { 3 } }", "impl T for S {}").replace("v7", "v8");
    p.save(&s);
    p.expect("v8 [4, 1, 2, 1, 5, 6, 7] late");
    // Removed while still being called, then put back.
    p.save(s.split("fn other").next().unwrap());
    p.expect("panicked late");
    p.save(&s.replace("v8", "v9"));
    p.expect("v9 [4, 1, 2, 1, 5, 6, 7] late");
}

#[test]
fn files_come_and_go() {
    let base = "pub fn turn() -> String { format!(\"v1\") }";
    let p = Live::start("files", TURNS, base);
    p.expect("v1 late");
    // Without `mod`, a file has no effect.
    p.write("score.rs", "pub struct Score(pub u32); pub fn score() -> Score { Score(1) }");
    p.expect("no `mod` leads to");
    p.save("#[path = \"score.rs\"] mod score; pub fn turn() -> String { format!(\"v2 {}\", score::score().0) }");
    p.expect("v2 1 late");
    // The new file reloads like any other.
    p.write("score.rs", "pub struct Score(pub u32); pub fn score() -> Score { Score(2) }");
    p.expect("v2 2 late");
    // Once its `mod` is removed, the type `Score` disappears.
    p.save(base);
    p.expect("restarting: a type in use is gone");
    p.expect("v1 late");
    // `mod` first, file next, in a new folder.
    p.save("mod bonus; pub fn turn() -> String { format!(\"v3 {}\", bonus::n()) }");
    p.expect("panicked late");
    std::fs::create_dir(p.sample.dir.join("src/game")).unwrap();
    p.write("game/bonus.rs", "pub fn n() -> u32 { 3 }");
    p.expect("v3 3 late");
    // Renaming the file, then the whole folder and back.
    p.save("mod prime; pub fn turn() -> String { format!(\"v4 {}\", prime::n()) }");
    std::fs::rename(p.sample.dir.join("src/game/bonus.rs"), p.sample.dir.join("src/game/prime.rs")).unwrap();
    p.expect("v4 3 late");
    std::fs::rename(p.sample.dir.join("src/game"), p.sample.dir.join("src/elsewhere")).unwrap();
    p.expect("panicked late");
    std::fs::rename(p.sample.dir.join("src/elsewhere"), p.sample.dir.join("src/game")).unwrap();
    p.expect("v4 3 late");
    // Removal.
    std::fs::remove_file(p.sample.dir.join("src/game/prime.rs")).unwrap();
    p.expect("panicked late");
    p.save(&base.replace("v1", "v5"));
    p.expect("v5 late");
    // A syntax error elsewhere does not lose a file modified at the same time.
    p.write("game/added.rs", "pub fn n() -> u32 { 6 }");
    p.save("mod added; pub fn turn() -> String { ");
    p.expect("the previous version keeps running");
    p.save("mod added; pub fn turn() -> String { format!(\"v6 {}\", added::n()) }");
    p.expect("v6 6 late");
}

/// Recursions compiled to machine code, in progress in four threads at the time of the reloads.
#[test]
fn compiled_calls_are_replaced() {
    let main = r#"
mod game;
fn main() {
    for _ in 0..3 { std::thread::spawn(|| loop { std::hint::black_box(game::turn()); }); }
    loop { println!("{}", game::turn()); std::thread::sleep(std::time::Duration::from_millis(5)); }
}
"#;
    let game = |v: u32, k: u64| {
        format!(
            r#"
trait Q {{ fn q(&self, n: u64) -> u64; }}
struct A; struct B;
impl Q for A {{ fn q(&self, n: u64) -> u64 {{ leaf(n) }} }}
impl Q for B {{ fn q(&self, n: u64) -> u64 {{ leaf(n) + {k} - {k} }} }}
fn leaf(n: u64) -> u64 {{ let mut s = 0; let mut i = 0; while i < n % 3 + 1 {{ s += {k}; i += 1; }} s / (n % 3 + 1) }}
fn tree(n: u64, q: &[&dyn Q; 2]) -> u64 {{ if n == 0 {{ q[0].q(n) }} else {{ let a = tree(n - 1, q); let b = tree(n - 1, q); if n % 2 == 0 {{ a.max(b) }} else {{ q[(n % 2) as usize].q(n) }} }} }}
pub fn turn() -> String {{ format!("v{v} {{}}", tree(9, &[&A, &B])) }}
"#
        )
    };
    let p = Live::start("calls", main, &game(1, 1));
    p.expect("v1 1");
    for i in 2..12u32 {
        // Time for the machine code to be in place.
        std::thread::sleep(Duration::from_millis(150));
        p.save(&game(i, i as u64 * 7));
        p.expect(&format!("v{i} {}", i * 7));
    }
}

/// The first loop makes the function hot before the others ever ran: it is optimized again later. All its forms, in
/// progress in several threads, must give way to the new version.
#[test]
fn functions_optimized_twice_are_replaced() {
    let main = r#"
mod game;
fn main() {
    for _ in 0..2 { std::thread::spawn(|| loop { std::hint::black_box(game::turn()); }); }
    loop { println!("{}", game::turn()); std::thread::sleep(std::time::Duration::from_millis(5)); }
}
"#;
    let game = |k: u64| {
        format!(
            r#"
fn leaf(n: u64) -> u64 {{ n % {k} }}
pub fn turn() -> String {{
    let v: Vec<u64> = (0..3000).collect();
    let (mut a, mut b) = (0, 0);
    for x in &v {{ a += leaf(*x); }}
    for (x, y) in v.iter().zip(v.iter().rev()) {{ b += x ^ y; }}
    for w in v.windows(2) {{ b += w[1] - w[0]; }}
    for (i, c) in v.chunks(7).enumerate() {{ b += i as u64 * c.iter().map(|x| leaf(*x)).max().unwrap(); }}
    format!("k{k} {{a}} {{b}}")
}}
"#
        )
    };
    let wanted = |k: u64| {
        let a: u64 = (0..3000).map(|n| n % k).sum();
        let b: u64 = (0..3000).map(|n| n ^ (2999 - n)).sum::<u64>() + 2999;
        let c: u64 = (0..429).map(|i| i * (i * 7..(i * 7 + 7).min(3000)).map(|n| n % k).max().unwrap()).sum();
        format!("k{k} {a} {}", b + c)
    };
    let p = Live::start("twice", main, &game(3));
    p.expect(&wanted(3));
    for k in 4..12 {
        // From the very first calls to the last form.
        std::thread::sleep(Duration::from_millis((k - 4) * 40));
        p.save(&game(k));
        p.expect(&wanted(k));
    }
}

/// A long-running task, and a new future at each turn.
const ASYNC: &str = r#"
mod game;
use std::{future::Future, pin::{Pin, pin}, task::{Context, Poll, Waker}};
fn step<F: Future + ?Sized>(f: Pin<&mut F>) -> Option<F::Output> { match f.poll(&mut Context::from_waker(Waker::noop())) { Poll::Ready(v) => Some(v), Poll::Pending => None } }
fn run<F: Future>(f: F) -> F::Output { let mut f = pin!(f); loop { if let Some(v) = step(f.as_mut()) { return v; } } }
fn main() {
    let mut task = Box::pin(game::task());
    let mut object: Pin<Box<dyn Future<Output = u32>>> = Box::pin(game::object());
    let mut suspended = Some(Box::pin(game::turn(0)));
    let _ = step(suspended.as_mut().unwrap().as_mut());
    let _ = step(object.as_mut());
    for n in 0.. {
        let _ = step(task.as_mut()); let _ = step(object.as_mut());
        let r = std::panic::catch_unwind(|| run(game::turn(n))).unwrap_or("panicked".into());
        println!("{r} | {}", if n > 20 { "late" } else { "early" });
        if n == 60 { let mut f = suspended.take().unwrap(); while let Some(()) = None { } println!("old {}", loop { if let Some(v) = step(f.as_mut()) { break v; } }); }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
"#;
const ASYNC_GAME: &str = r#"
use std::{future::Future, pin::Pin, task::{Context, Poll}};
pub struct Pause(bool);
impl Future for Pause { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
pub fn pause() -> Pause { Pause(false) }
struct End(&'static str);
impl Drop for End { fn drop(&mut self) { if self.0.len() > 100 { println!("{}", self.0); } } }
pub async fn task() { let _f = End("t"); let mut n = 0u64; loop { n = inner(n).await; let s = text(n); if n % 10 == 0 { println!("task {s}"); } pause().await; } }
async fn inner(n: u64) -> u64 { let _f = End("i"); pause().await; n + 1 }
fn text(n: u64) -> String { format!("t1 {}", n * 0) }
pub async fn object() -> u32 { let _f = End("o"); loop { inner(3).await; println!("object"); } }
pub async fn turn(n: u64) -> String { let a = middle(n).await; pause().await; a + "!" }
async fn middle(n: u64) -> String { let _f = End("m"); pause().await; format!("v1 {}", n * 0) }
"#;

#[test]
fn async_bodies() {
    let p = Live::start("async", ASYNC, ASYNC_GAME);
    p.expect("task t1 0");
    p.expect("v1 0! | late");
    // An ordinary function also changes for the futures that exist.
    let mut s = ASYNC_GAME.replace("t1", "t2");
    p.save(&s);
    p.expect("task t2 0");
    // A body awaited by others, with a larger layout: the new futures change.
    s = s.replace(
        "pause().await; format!(\"v1 {}\", n * 0)",
        "let t = [n; 40]; pause().await; format!(\"v2 {}\", t.len())",
    );
    p.save(&s);
    p.expect("the old code of middle");
    p.expect("v2 40! | late");
    p.expect("task t2 0");
    // The future suspended since the beginning finishes on the old code.
    p.expect("old v1 0!");
    // `inner` is awaited by a task that never ends: the task keeps the old version.
    s = s
        .replace("pause().await; n + 1", "let t = [n; 9]; pause().await; pause().await; t[8] + 1000")
        .replace("t2", "t3");
    p.save(&s);
    p.expect("the old code of inner");
    p.expect("task t3 0");
    p.expect("object");
    // Type error, then back.
    p.save(&s.replace("t.len())", "t.missing())"));
    p.expect("panicked | late");
    p.save(&s.replace("v2", "v3"));
    p.expect("v3 40! | late");
    p.expect("task t3 0");
}

/// A function that was never called, and so never translated, goes away while the future that names it changes.
#[test]
fn a_function_never_called_goes_away_with_futures() {
    let game = ASYNC_GAME.replace(
        "let _f = End(\"m\"); pause().await;",
        "let _f = End(\"m\"); if n == u64::MAX { return rare(n); } pause().await;",
    ) + "fn rare(n: u64) -> String { format!(\"rare {n}\") }\n";
    let p = Live::start("async-gone", ASYNC, &game);
    p.expect("v1 0! | late");
    p.save(&ASYNC_GAME.replace("v1", "v2"));
    p.expect("v2 0! | late");
    p.expect("task t1 0");
}

/// Threads start programs endlessly, with code of the VM in the child, during the reloads.
const CHILDREN: &str = r#"
mod game;
use std::{thread, time::Duration};
fn main() {
    // Threads start programs endlessly during the reloads.
    for k in 0..4 { thread::spawn(move || loop { println!("back{k} {}", game::child(k)); }); }
    thread::spawn(|| loop { println!("long {}", game::long()); });
    for n in 0.. { println!("{} {}", game::turn(), if n > 20 { "late" } else { "early" }); thread::sleep(Duration::from_millis(20)); }
}
"#;
const LAUNCH: &str = r#"
use std::{io::Write, os::unix::process::CommandExt, process::Command};
fn text(c: &mut Command) -> String { String::from_utf8(c.output().unwrap().stdout).unwrap().trim().replace('\n', "+") }
pub fn turn() -> String { text(Command::new("sh").args(["-c", "echo $A"]).env("A", "v1")) }
fn in_the_child() -> String { format!("child-{}", "v1") }
// Without going through `stdout()`: another thread may hold its lock at the time of the `fork`, and the child would block, as in native code.
pub fn child(k: u32) -> String { unsafe { text(Command::new("echo").arg(k.to_string()).pre_exec(|| { std::mem::ManuallyDrop::new(<std::fs::File as std::os::fd::FromRawFd>::from_raw_fd(1)).write_all((in_the_child() + "\n").as_bytes()) })) } }
pub fn long() -> String { text(Command::new("sh").args(["-c", "sleep 1; echo done-v1"])) }
"#;

#[test]
fn commands_keep_running_across_reloads() {
    let p = Live::start("commands", CHILDREN, LAUNCH);
    p.expect("v1 late");
    for n in 2..8 {
        p.save(&LAUNCH.replace("v1", &format!("v{n}")));
        p.expect(&format!("v{n} late"));
        // No thread stayed blocked, and each one takes the new code.
        for k in 0..4 {
            p.expect(&format!("back{k} child-v{n}+{k}"));
        }
    }
    p.expect("long done-v7");
}

/// The program handles Ctrl-C itself and ends: so does the watch, instead of waiting for a modification.
#[test]
fn a_handled_signal_ends_the_watch() {
    let main = r#"
mod game;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
static END: AtomicBool = AtomicBool::new(false);
extern "C" fn end(_: i32) { END.store(true, SeqCst); }
unsafe extern "C" { fn signal(s: i32, h: usize) -> usize; }
fn main() {
    unsafe { signal(2, end as *const () as usize); }
    println!("{}", game::ready());
    while !END.load(SeqCst) { std::thread::sleep(std::time::Duration::from_millis(10)); }
    println!("goodbye");
}
"#;
    let mut p = Live::start("signal", main, "pub fn ready() -> &'static str { \"ready\" }\n");
    p.expect("ready");
    unsafe {
        libc::kill(p.child.id() as i32, libc::SIGINT);
    }
    p.expect("goodbye");
    assert_eq!(p.child.wait().unwrap().code(), Some(130));
}

/// An error of the machine in a thread of the program is printed and stops the program, which would otherwise wait for it.
#[test]
fn an_error_in_a_thread_is_reported() {
    let p = Sample::program(
        "thread",
        "unsafe extern \"C\" { fn kao_missing(); }\nfn main() { let (t, r) = std::sync::mpsc::channel::<u32>(); let guard = t.clone(); std::thread::spawn(move || { unsafe { kao_missing() }; t.send(1).unwrap(); }); println!(\"{:?}\", r.recv()); drop(guard); }\n",
    );
    let mut c =
        p.kaochbuan(&["run", "--quiet", "--no-check"]).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().unwrap();
    let end = Instant::now() + Duration::from_secs(60);
    let code = loop {
        if let Some(s) = c.try_wait().unwrap() {
            break s.code();
        }
        if Instant::now() > end {
            let _ = c.kill();
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let mut text = String::new();
    std::io::Read::read_to_string(&mut c.stderr.take().unwrap(), &mut text).unwrap();
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("a thread stopped") && text.contains("kao_missing"), "{text}");
}

/// A constant of a trait gives its length to an array: the values that exist have the old one.
#[test]
fn a_length_from_a_constant_restarts() {
    let main = r#"
mod game;
fn main() { let kept = game::Holder::<game::Kind> { cells: game::fresh() }; loop { println!("{} {}", size_of_val(&kept), game::sizes()); std::thread::sleep(std::time::Duration::from_millis(20)); } }
"#;
    let game = "pub trait Sized2 { type Cells; const LEN: usize; }\npub struct Kind;\npub const SIZE: usize = <Kind as Sized2>::LEN;\nimpl Sized2 for Kind { type Cells = [u8; <Kind as Sized2>::LEN]; const LEN: usize = 4; }\npub struct Holder<T: Sized2> { pub cells: T::Cells }\npub fn fresh() -> [u8; SIZE] { [0; SIZE] }\npub fn sizes() -> String { format!(\"{} {SIZE}\", size_of::<Holder<Kind>>()) }\n";
    let p = Live::start("length", main, game);
    p.expect("4 4 4");
    p.save(&game.replace("= 4;", "= 6;"));
    p.expect("restarting: the layout of");
    p.expect("6 6 6");
}

/// A body that computes the length of an array goes away with it, while the types that name this length are still known.
#[test]
fn a_length_can_go_away() {
    let main = r#"
mod game;
fn main() { loop { println!("{}", game::turn()); std::thread::sleep(std::time::Duration::from_millis(20)); } }
"#;
    let game = "pub trait Len { const LEN: usize; }\npub struct Kind;\nimpl Len for Kind { const LEN: usize = 4; }\npub struct Holder<T>(pub T);\nfn held<T: Default>() -> usize { size_of_val(&Holder(T::default())) }\npub fn turn() -> String { let n = held::<[u8; <Kind as Len>::LEN * 2]>(); format!(\"v1 {n}\") }\n";
    let p = Live::start("length-gone", main, game);
    p.expect("v1 8");
    let gone = game.replace("held::<[u8; <Kind as Len>::LEN * 2]>()", "held::<u16>()").replace("v1", "v2");
    p.save(&gone);
    p.expect("v2 2");
    p.save(&gone.replace("v2", "v3"));
    p.expect("v3 2");
    p.save(&game.replace("v1", "v4"));
    p.expect("v4 8");
}

/// `line!` and the others follow the code, even where only its position changes.
#[test]
fn positions_follow_the_code() {
    let main = "mod game;\nfn main() { loop { println!(\"{}\", game::turn()); std::thread::sleep(std::time::Duration::from_millis(20)); } }\n";
    let game = "pub fn turn() -> String { format!(\"{} {} {} {LINE}.\", line!(), concat!(file!(), \":\", line!()), module_path!()) }\nconst LINE: u32 = line!();\n";
    let l = Live::start("positions", main, game);
    l.expect("1 src/game.rs:1 sample::game 2.");
    l.save(&format!("\n// Above\n{game}"));
    l.expect("3 src/game.rs:3 sample::game 4.");
    l.save(&game.replace("const", "\nconst"));
    l.expect("1 src/game.rs:1 sample::game 3.");
}

/// A frame stays in the base code of `spin` while other calls optimize it, then the function changes. Once the new
/// version was called `calls` times, the frame turns enough to ask for optimized code: it must finish on its own code,
/// and leave the new version in place.
fn an_old_frame_becomes_hot(name: &str, calls: u32) {
    let main = r#"
mod game;
use std::{hint::black_box, sync::atomic::{AtomicBool, Ordering::SeqCst}, thread, time::Duration};
static INSIDE: AtomicBool = AtomicBool::new(false);
static GO: AtomicBool = AtomicBool::new(false);
pub fn turn() { INSIDE.store(true, SeqCst); while !GO.load(SeqCst) { thread::sleep(Duration::from_millis(5)); } }
fn main() {
    // Through a pointer: a caller would keep a copy of the function.
    let spin: fn(u32) -> u32 = black_box(game::spin);
    let old = thread::spawn(move || spin(5000));
    while !INSIDE.load(SeqCst) { thread::sleep(Duration::from_millis(5)); }
    for _ in 0..100 { spin(1); }
    println!("ready {}", spin(1));
    while spin(1) == 1 { thread::sleep(Duration::from_millis(5)); }
    for _ in 1..CALLS { spin(1); }
    GO.store(true, SeqCst);
    let old = old.join().unwrap();
    println!("old frame {old}, new calls {}", spin(1));
    loop { thread::sleep(Duration::from_millis(100)); }
}
"#;
    let game = "pub fn spin(n: u32) -> u32 { let mut i = 0; while i < n { if n > 1 { crate::turn(); } i += 1; } 1 }";
    let p = Live::start(name, &main.replace("CALLS", &calls.to_string()), game);
    p.expect("ready 1");
    p.save(&game.replace("} 1 }", "} 2 }"));
    p.expect("old frame 1, new calls 2");
}

#[test]
fn an_old_frame_does_not_bring_its_version_back() {
    an_old_frame_becomes_hot("old-frame", 1);
}

#[test]
fn an_old_frame_does_not_enter_the_new_version() {
    an_old_frame_becomes_hot("old-frame-warm", 100);
}
