//! C code of the project: compiled by its `build.rs`, or library named by `#[link]`.
mod common;

use std::{process::Command, time::Duration};

use common::{Sample, alone, append, follow, text};

const BUILD: &str = r#"
use std::process::Command;
fn run(c: &mut Command) { assert!(c.status().unwrap().success()); }
fn main() {
    let out = std::env::var("OUT_DIR").unwrap();
    for f in ["one", "two"] {
        println!("cargo::rerun-if-changed=c/{f}.c");
        // Like the `cc` crate in many projects: the symbols are hidden.
        run(Command::new("cc").args(["-c", "-fPIC", "-O1", "-fvisibility=hidden", "-o"]).arg(format!("{out}/{f}.o")).arg(format!("c/{f}.c")));
    }
    run(Command::new("ar").arg("crs").args([format!("{out}/libone.a"), format!("{out}/one.o"), format!("{out}/two.o")]));
    run(Command::new("cc").args(["-shared", "-fPIC", "-o"]).arg(format!("{out}/libshared.so")).arg("c/shared.c"));
    println!("cargo::rustc-link-search=native={out}");
    println!("cargo::rustc-link-lib=static=one");
    println!("cargo::rustc-link-arg-bins=-Wl,-rpath,{out}");
}
"#;
const ONE: &str = r#"
#include <stdarg.h>
#include <pthread.h>
#include <stdlib.h>
typedef struct { double x; int n; } Pair;
typedef struct { long a, b, c; } Triple;
/* Same name as a global function of the other file: this is not the one Rust must see. */
static int secret(void) { return 1; }
int v1_secrets(void) { return secret(); }
int counter = 10;
int next_count(void) { return ++counter; }
Pair exchange(Pair c) { Pair r = { c.n, (int)c.x }; return r; }
Triple triple(Triple t, int k) { Triple r = { t.c * k, t.b * k, t.a * k }; return r; }
int sum_ints(int n, ...) { va_list l; va_start(l, n); int s = 0; while (n--) s += va_arg(l, int); va_end(l); return s; }
long apply_all(long (*f)(void *, long), void *d, long n) { long s = 0; for (long i = 0; i < n; i++) s += f(d, i); return s; }
/* Same names as intrinsics of Rust. */
int offset(int x, int y) { return x * 100 + y; }
long forget(long x) { return x + 1; }
unsigned __int128 wide(unsigned __int128 x, long k) { return x * k; }
/* A single integer register remains: `x` goes to the stack, at a multiple of 16, and `f` takes the register. */
long wide_on_stack(long a, long b, long c, long d, long e, __int128 x, long f, long g, __int128 y) { return a + b + c + d + e + (long)(x >> 64) * 10 + (long)x * 100 + f * 1000 + g * 10000 + (long)(y >> 64) * 100000 + (long)y * 1000000; }
struct job { long (*f)(void *, long); void *d; long r; };
static void *worker(void *p) { struct job *j = p; j->r = apply_all(j->f, j->d, 100); return 0; }
long in_threads(long (*f)(void *, long), void *d) { pthread_t t[4]; struct job j[4]; long s = 0; for (int i = 0; i < 4; i++) { j[i] = (struct job){ f, d, 0 }; pthread_create(&t[i], 0, worker, &j[i]); } for (int i = 0; i < 4; i++) { pthread_join(t[i], 0); s += j[i].r; } return s; }
"#;
const TWO: &str =
    "int secret(void) { return 2; }\nconst char *greeting = \"hello\";\nint version(void) { return 1; }\n";
const SHARED: &str = "int shared_times(int x) { return x * 7; }\n";
const MAIN: &str = r#"
use std::{ffi::*, sync::atomic::*};
#[repr(C)] #[derive(Debug, Clone, Copy)] struct Pair { x: f64, n: c_int }
#[repr(C)] #[derive(Debug, Clone, Copy)] struct Triple { a: c_long, b: c_long, c: c_long }
type Callback = extern "C" fn(*mut c_void, c_long) -> c_long;
macro_rules! prefix { ($n:ident) => { concat!("v", 1, "_", stringify!($n)) }; }
unsafe extern "C" {
    fn secret() -> c_int;
    #[link_name = prefix!(secrets)] fn other() -> c_int;
    static mut counter: c_int;
    static greeting: *const c_char;
    fn next_count() -> c_int;
    fn exchange(c: Pair) -> Pair;
    fn triple(t: Triple, k: c_int) -> Triple;
    fn sum_ints(n: c_int, ...) -> c_int;
    fn apply_all(f: Callback, d: *mut c_void, n: c_long) -> c_long;
    fn in_threads(f: Callback, d: *mut c_void) -> c_long;
    fn version() -> c_int;
    fn offset(x: c_int, y: c_int) -> c_int;
    fn forget(x: c_long) -> c_long;
    fn wide(x: u128, k: c_long) -> u128;
    fn wide_on_stack(a: c_long, b: c_long, c: c_long, d: c_long, e: c_long, x: i128, f: c_long, g: c_long, y: i128) -> c_long;
}
#[link(name = "shared")] unsafe extern "C" { fn shared_times(x: c_int) -> c_int; }
extern "C" fn add(d: *mut c_void, i: c_long) -> c_long { let n = unsafe { &*(d as *const AtomicI64) }; n.fetch_add(i, Ordering::Relaxed); i * 2 }
fn main() {
    unsafe {
        println!("{} {}", secret(), other());
        counter = 41;
        println!("{} {}", next_count(), *(&raw const counter));
        println!("{:?}", CStr::from_ptr(greeting));
        println!("{:?} {:?}", exchange(Pair { x: 7.0, n: 3 }), triple(Triple { a: 1, b: 2, c: 3 }, 10));
        println!("{} {}", sum_ints(3, 4, 5, 6), shared_times(6));
        println!("{} {}", offset(3, 4), forget(41));
        println!("{:x} {}", wide(5 << 64 | 9, 3), wide_on_stack(1, 1, 1, 1, 1, 2 << 64 | 3, 4, 5, 6 << 64 | 7));
        let n = AtomicI64::new(0);
        let p = &n as *const _ as *mut c_void;
        println!("{} {} {}", apply_all(add, p, 2000), in_threads(add, p), n.load(Ordering::Relaxed));
        println!("version {}{}", version(), include_str!("suffix.txt"));
    }
    while std::env::args().len() > 1 { std::thread::sleep(std::time::Duration::from_millis(20)); }
}
"#;

fn project(name: &str) -> Sample {
    Sample::new(
        name,
        &[
            ("Cargo.toml", &alone("with-c", "")),
            ("build.rs", BUILD),
            ("src/main.rs", MAIN),
            ("src/suffix.txt", ""),
            ("c/one.c", ONE),
            ("c/two.c", TWO),
            ("c/shared.c", SHARED),
        ],
    )
}
/// Its own cache: the test looks at what is put there.
fn vm(p: &Sample, args: &[&str]) -> Command {
    let mut c = p.kaochbuan(args);
    c.env("KAO_CACHE", p.dir.join("cache"));
    c
}

#[test]
fn c_code_of_the_project() {
    let p = project("libs");
    let native = Command::new("cargo").args(["run", "--offline", "-q"]).current_dir(&p.dir).output().unwrap();
    assert!(native.status.success(), "{}", text(&native.stderr));
    // The second run reuses the objects already gathered.
    for turn in 0..2 {
        let r = vm(&p, &["run", "--quiet"]).output().unwrap();
        assert_eq!(text(&r.stdout), text(&native.stdout), "run {turn}: {}", text(&r.stderr));
        assert_eq!(std::fs::read_dir(p.dir.join("cache/c")).unwrap().count(), 2);
    }
    // Uncaught payload whose type only contains a `String`.
    p.write("src/main.rs", "extern \"C\" fn f(_: *mut std::ffi::c_void, _: std::ffi::c_long) -> std::ffi::c_long { std::panic::panic_any(vec![Some(String::from(\"in\"))]) }\nunsafe extern \"C\" { fn apply_all(f: extern \"C\" fn(*mut std::ffi::c_void, std::ffi::c_long) -> std::ffi::c_long, d: *mut std::ffi::c_void, n: std::ffi::c_long) -> std::ffi::c_long; }\nfn main() { unsafe { apply_all(f, std::ptr::null_mut(), 1); } }");
    let r = vm(&p, &["run", "--quiet"]).output().unwrap();
    assert!(
        r.status.code() == Some(1) && text(&r.stderr).contains("payload of type"),
        "{} {}",
        r.status,
        text(&r.stderr)
    );
    // Missing library: the reason is given.
    p.write(
        "src/main.rs",
        "#[link(name = \"nowhere\")] unsafe extern \"C\" { fn nothing(); }\nfn main() { unsafe { nothing() } }",
    );
    let r = vm(&p, &["run", "--quiet"]).output().unwrap();
    assert!(!r.status.success() && text(&r.stderr).contains("nowhere"), "{}", text(&r.stderr));
}

#[test]
fn changed_c_code_restarts() {
    let p = project("libs-watch");
    let (mut child, rx) = follow(vm(&p, &["watch", "--no-check"]).args(["--", "stay"]));
    let wait = |what: &str| loop {
        match rx.recv_timeout(Duration::from_secs(40)) {
            Ok(l) if l == what => return true,
            Ok(_) => {}
            Err(_) => return false,
        }
    };
    let first = wait("version 1");
    p.write("c/two.c", &TWO.replace("return 1;", "return 25;"));
    let second = first && wait("version 25");
    // The root is watched too.
    p.write("build.rs", &format!("{BUILD}\n// end"));
    let third = second && wait("version 25");
    append(
        &p.dir.join("Cargo.toml"),
        "# end
",
    );
    let fourth = third && wait("version 25");
    // An included file too.
    p.write("src/suffix.txt", " bis");
    let fifth = fourth && wait("version 25 bis");
    let _ = child.kill();
    let _ = child.wait();
    assert!(fifth, "start: {first}, C: {second}, build.rs: {third}, Cargo.toml: {fourth}, included file: {fifth}");
}
