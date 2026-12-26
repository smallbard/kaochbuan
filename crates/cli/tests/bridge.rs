//! Native bridge: call, `dyn Trait` called back, panic in each direction (step 2 of ADR 0001).
use std::{path::{Path, PathBuf}, process::{Command, Output}};

const LIB: &str = r#"
pub trait Shape { fn area(&self) -> f64; fn name(&self, prefix: &str) -> String; fn grow(&mut self, k: f64); fn double(&self) -> f64 { self.area() * 2.0 } }
#[derive(Debug, Clone, PartialEq)]
pub struct Summary { pub n: u8, pub total: u64, pub words: Vec<String>, pub rest: Option<Box<u32>> }
pub fn sum(v: &[u32]) -> Summary { Summary { n: v.len() as u8, total: v.iter().map(|x| *x as u64).sum(), words: vec![format!("{}", v.len())], rest: v.last().map(|x| Box::new(*x)) } }
impl Summary { pub fn merge(mut self, o: &Summary) -> Summary { self.total += o.total; self.words.extend(o.words.iter().cloned()); self } }
pub fn measure(f: &dyn Shape) -> f64 { f.area() + f.double() }
pub fn label(f: &dyn Shape, p: &str) -> String { let s = f.name(p); format!("<{s}>") }
pub fn enlarge(f: &mut dyn Shape) { f.grow(2.0) }
pub fn swallow(f: Box<dyn Shape>) -> f64 { f.area() }
pub trait Wide { fn wide(&self, a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64) -> u64; #[track_caller] fn line(&self, a: u64) -> u64; }
pub fn widest(w: &dyn Wide) -> u64 { w.wide(1, 2, 3, 4, 5, 6, 7, 8, 9) + w.line(1_000_000_000) }
pub fn fails(n: u32) -> u32 { if n % 2 == 1 { panic!("odd {n}") } n / 2 }
pub fn private() -> u32 { use std::sync::atomic::*; static N: AtomicU32 = AtomicU32::new(0); N.fetch_add(1, Ordering::Relaxed) }
pub struct Guard<'a>(pub &'a mut Vec<u32>);
impl Drop for Guard<'_> { fn drop(&mut self) { self.0.push(99); } }
pub fn under_guard(v: &mut Vec<u32>, f: &dyn Shape) -> f64 { let _g = Guard(v); f.area() }
"#;
const MAIN: &str = r#"
use fastlib::*;
use std::{panic::{catch_unwind, AssertUnwindSafe}, sync::atomic::*, time::*};
static ALIVE: AtomicI32 = AtomicI32::new(0);
struct Square(f64);
impl Square { fn new(c: f64) -> Square { ALIVE.fetch_add(1, Ordering::Relaxed); Square(c) } }
impl Drop for Square { fn drop(&mut self) { ALIVE.fetch_sub(1, Ordering::Relaxed); } }
impl Shape for Square {
    fn area(&self) -> f64 { if self.0 < 0.0 { std::panic::panic_any(-7i64) } self.0 * self.0 }
    fn name(&self, p: &str) -> String { format!("{p} square {}", self.0) }
    fn grow(&mut self, k: f64) { self.0 *= k; }
}
struct Circle;
impl Wide for Circle { fn wide(&self, a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64) -> u64 { [a, b, c, d, e, f, g, h, i].iter().fold(0, |s, x| s * 10 + x) } fn line(&self, a: u64) -> u64 { a } }
impl Shape for Circle { fn area(&self) -> f64 { 3.0 } fn name(&self, p: &str) -> String { p.to_uppercase() } fn grow(&mut self, _: f64) {} fn double(&self) -> f64 { 100.0 } }
fn turn() -> String {
    let b = sum(&[1, 2, 3]).merge(&sum(&[10; 5]));
    let mut c = Square::new(3.0);
    let before = measure(&c);
    enlarge(&mut c);
    let boxed = swallow(Box::new(Square::new(5.0)));
    let e: Vec<_> = (3..5).map(|n| catch_unwind(|| fails(n)).map_err(|e| e.downcast_ref::<String>().cloned())).collect();
    let mut v = vec![1];
    let r = catch_unwind(AssertUnwindSafe(|| under_guard(&mut v, &Square::new(-1.0)))).map_err(|e| e.downcast_ref::<i64>().copied());
    let after = catch_unwind(|| 5).is_ok() && !std::thread::panicking();
    format!("{b:?} {before} {} {} {} {boxed} {e:?} {r:?} {v:?} {after} {} {}", widest(&Circle), measure(&c), measure(&Circle), label(&c, "the"), ALIVE.load(Ordering::Relaxed) - 1)
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let secs: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let (t, first) = (Instant::now(), turn());
    let mut n = 0;
    while n < 200 || t.elapsed() < Duration::from_secs(secs) {
        let r = turn();
        if r != first { println!("DIFFERENT {r}"); return; }
        assert_eq!(private(), n);
        n += 1;
        if n > 200 { std::thread::sleep(Duration::from_millis(5)); }
    }
    println!("{first}");
}
"#;

fn run(dir: &Path, secs: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--native", "fastlib"]).arg(dir).args(["--", secs]).env("KAO_BRIDGE_LOG", "1").env("MALLOC_PERTURB_", "170").output().unwrap()
}

#[test]
fn call_callback_and_panics() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("bridge");
    let _ = std::fs::remove_dir_all(&dir);
    for d in ["app/src", "fastlib/src"] { std::fs::create_dir_all(dir.join(d)).unwrap(); }
    let package = |n: &str, more: &str| format!("[package]\nname = \"{n}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{more}[workspace]\n");
    std::fs::write(dir.join("app/Cargo.toml"), package("app", "[dependencies]\nfastlib = { path = \"../fastlib\" }\n")).unwrap();
    std::fs::write(dir.join("fastlib/Cargo.toml"), package("fastlib", "")).unwrap();
    std::fs::write(dir.join("app/src/main.rs"), MAIN).unwrap();
    std::fs::write(dir.join("fastlib/src/lib.rs"), LIB).unwrap();
    let app = dir.join("app");
    let native = Command::new("cargo").args(["run", "--offline", "-q", "--", "0"]).current_dir(&app).output().unwrap();
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stderr));
    let text = |v: &[u8]| String::from_utf8_lossy(v).into_owned();
    // First run: the bridges arrive along the way. Second: they are used from the first call.
    for (turn, secs) in ["6", "0"].into_iter().enumerate() {
        let vm = run(&app, secs);
        let log = text(&vm.stderr);
        assert_eq!(text(&vm.stdout), text(&native.stdout), "run {turn}: {log}");
        for f in ["sum", "merge", "measure", "label", "enlarge", "swallow", "fails", "under_guard", "widest"] { assert!(log.contains(&format!("{f} is now native")), "run {turn}, {f}: {log}"); }
        assert!(!log.contains("private is now native"), "{log}");
        assert!(turn == 0 || !log.contains("remains interpreted") || log.contains("mutable static N"), "{log}");
    }
}
