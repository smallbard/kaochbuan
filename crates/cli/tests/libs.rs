//! Code C du projet : compilé par son `build.rs`, ou bibliothèque nommée par `#[link]`.
use std::{io::{BufRead, BufReader}, path::{Path, PathBuf}, process::{Command, Stdio}, sync::mpsc::channel, time::Duration};

const BUILD: &str = r#"
use std::process::Command;
fn run(c: &mut Command) { assert!(c.status().unwrap().success()); }
fn main() {
    let out = std::env::var("OUT_DIR").unwrap();
    for f in ["un", "deux"] {
        println!("cargo::rerun-if-changed=c/{f}.c");
        // Comme la crate `cc` dans beaucoup de projets : les symboles sont cachés.
        run(Command::new("cc").args(["-c", "-fPIC", "-O1", "-fvisibility=hidden", "-o"]).arg(format!("{out}/{f}.o")).arg(format!("c/{f}.c")));
    }
    run(Command::new("ar").arg("crs").args([format!("{out}/libun.a"), format!("{out}/un.o"), format!("{out}/deux.o")]));
    run(Command::new("cc").args(["-shared", "-fPIC", "-o"]).arg(format!("{out}/libpartage.so")).arg("c/partage.c"));
    println!("cargo::rustc-link-search=native={out}");
    println!("cargo::rustc-link-lib=static=un");
    println!("cargo::rustc-link-arg-bins=-Wl,-rpath,{out}");
}
"#;
const UN: &str = r#"
#include <stdarg.h>
#include <pthread.h>
#include <stdlib.h>
typedef struct { double x; int n; } Couple;
typedef struct { long a, b, c; } Trio;
/* Même nom qu'une fonction globale de l'autre fichier : ce n'est pas celle que Rust doit voir. */
static int secret(void) { return 1; }
int v1_secrets(void) { return secret(); }
int compteur = 10;
int avance(void) { return ++compteur; }
Couple echange(Couple c) { Couple r = { c.n, (int)c.x }; return r; }
Trio trio(Trio t, int k) { Trio r = { t.c * k, t.b * k, t.a * k }; return r; }
int somme(int n, ...) { va_list l; va_start(l, n); int s = 0; while (n--) s += va_arg(l, int); va_end(l); return s; }
long applique(long (*f)(void *, long), void *d, long n) { long s = 0; for (long i = 0; i < n; i++) s += f(d, i); return s; }
struct job { long (*f)(void *, long); void *d; long r; };
static void *tourne(void *p) { struct job *j = p; j->r = applique(j->f, j->d, 100); return 0; }
long en_threads(long (*f)(void *, long), void *d) { pthread_t t[4]; struct job j[4]; long s = 0; for (int i = 0; i < 4; i++) { j[i] = (struct job){ f, d, 0 }; pthread_create(&t[i], 0, tourne, &j[i]); } for (int i = 0; i < 4; i++) { pthread_join(t[i], 0); s += j[i].r; } return s; }
"#;
const DEUX: &str = "int secret(void) { return 2; }\nconst char *texte = \"bonjour\";\nint version(void) { return 1; }\n";
const PARTAGE: &str = "int partagee(int x) { return x * 7; }\n";
const MAIN: &str = r#"
use std::{ffi::*, sync::atomic::*};
#[repr(C)] #[derive(Debug, Clone, Copy)] struct Couple { x: f64, n: c_int }
#[repr(C)] #[derive(Debug, Clone, Copy)] struct Trio { a: c_long, b: c_long, c: c_long }
type Rappel = extern "C" fn(*mut c_void, c_long) -> c_long;
macro_rules! prefixe { ($n:ident) => { concat!("v", 1, "_", stringify!($n)) }; }
unsafe extern "C" {
    fn secret() -> c_int;
    #[link_name = prefixe!(secrets)] fn autre() -> c_int;
    static mut compteur: c_int;
    static texte: *const c_char;
    fn avance() -> c_int;
    fn echange(c: Couple) -> Couple;
    fn trio(t: Trio, k: c_int) -> Trio;
    fn somme(n: c_int, ...) -> c_int;
    fn applique(f: Rappel, d: *mut c_void, n: c_long) -> c_long;
    fn en_threads(f: Rappel, d: *mut c_void) -> c_long;
    fn version() -> c_int;
}
#[link(name = "partage")] unsafe extern "C" { fn partagee(x: c_int) -> c_int; }
extern "C" fn ajoute(d: *mut c_void, i: c_long) -> c_long { let n = unsafe { &*(d as *const AtomicI64) }; n.fetch_add(i, Ordering::Relaxed); i * 2 }
fn main() {
    unsafe {
        println!("{} {}", secret(), autre());
        compteur = 41;
        println!("{} {}", avance(), *(&raw const compteur));
        println!("{:?}", CStr::from_ptr(texte));
        println!("{:?} {:?}", echange(Couple { x: 7.0, n: 3 }), trio(Trio { a: 1, b: 2, c: 3 }, 10));
        println!("{} {}", somme(3, 4, 5, 6), partagee(6));
        let n = AtomicI64::new(0);
        let p = &n as *const _ as *mut c_void;
        println!("{} {} {}", applique(ajoute, p, 2000), en_threads(ajoute, p), n.load(Ordering::Relaxed));
        println!("version {}{}", version(), include_str!("suffixe.txt"));
    }
    while std::env::args().len() > 1 { std::thread::sleep(std::time::Duration::from_millis(20)); }
}
"#;

fn project(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    for d in ["src", "c"] { std::fs::create_dir_all(dir.join(d)).unwrap(); }
    for (f, t) in [("Cargo.toml", "[package]\nname = \"avec-c\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n"), ("build.rs", BUILD), ("src/main.rs", MAIN), ("src/suffixe.txt", ""), ("c/un.c", UN), ("c/deux.c", DEUX), ("c/partage.c", PARTAGE)] { std::fs::write(dir.join(f), t).unwrap(); }
    dir
}
fn vm(dir: &Path) -> Command { let mut c = Command::new(env!("CARGO_BIN_EXE_kaochbuan")); c.args(["run", "--quiet"]).arg(dir).env("KAO_CACHE", dir.join("cache")); c }

#[test]
fn c_code_of_the_project() {
    let dir = project("libs");
    let native = Command::new("cargo").args(["run", "--offline", "-q"]).current_dir(&dir).output().unwrap();
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stderr));
    // La deuxième exécution reprend les objets déjà réunis.
    for turn in 0..2 {
        let r = vm(&dir).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&r.stdout), String::from_utf8_lossy(&native.stdout), "passage {turn} : {}", String::from_utf8_lossy(&r.stderr));
        assert_eq!(std::fs::read_dir(dir.join("cache/c")).unwrap().count(), 2);
    }
    // Bibliothèque absente : la raison est donnée.
    std::fs::write(dir.join("src/main.rs"), "#[link(name = \"nulle_part\")] unsafe extern \"C\" { fn rien(); }\nfn main() { unsafe { rien() } }").unwrap();
    let r = vm(&dir).output().unwrap();
    assert!(!r.status.success() && String::from_utf8_lossy(&r.stderr).contains("nulle_part"), "{}", String::from_utf8_lossy(&r.stderr));
}

#[test]
fn changed_c_code_restarts() {
    let dir = project("libs-watch");
    let mut child = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["watch", "--no-check"]).arg(&dir).args(["--", "reste"]).env("KAO_CACHE", dir.join("cache")).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
    let out = child.stdout.take().unwrap();
    let (tx, rx) = channel();
    std::thread::spawn(move || BufReader::new(out).lines().map_while(Result::ok).for_each(|l| { let _ = tx.send(l); }));
    let wait = |what: &str| loop { match rx.recv_timeout(Duration::from_secs(40)) { Ok(l) if l == what => return true, Ok(_) => {} Err(_) => return false } };
    let first = wait("version 1");
    std::fs::write(dir.join("c/deux.c"), DEUX.replace("return 1;", "return 25;")).unwrap();
    let second = first && wait("version 25");
    // La racine aussi est surveillée.
    std::fs::write(dir.join("build.rs"), format!("{BUILD}\n// fin")).unwrap();
    let third = second && wait("version 25");
    let toml = std::fs::read_to_string(dir.join("Cargo.toml")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), toml + "# fin\n").unwrap();
    let fourth = third && wait("version 25");
    // Un fichier inclus aussi.
    std::fs::write(dir.join("src/suffixe.txt"), " bis").unwrap();
    let fifth = fourth && wait("version 25 bis");
    let _ = child.kill();
    let _ = child.wait();
    assert!(fifth, "départ : {first}, C : {second}, build.rs : {third}, Cargo.toml : {fourth}, fichier inclus : {fifth}");
}
