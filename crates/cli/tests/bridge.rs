//! Pont natif : appel, `dyn Trait` rappelé, panic dans chaque sens (étape 2 de l'ADR 0001).
use std::{path::{Path, PathBuf}, process::{Command, Output}};

const LIB: &str = r#"
pub trait Forme { fn aire(&self) -> f64; fn nom(&self, prefixe: &str) -> String; fn grandir(&mut self, k: f64); fn double(&self) -> f64 { self.aire() * 2.0 } }
#[derive(Debug, Clone, PartialEq)]
pub struct Bilan { pub n: u8, pub total: u64, pub mots: Vec<String>, pub reste: Option<Box<u32>> }
pub fn somme(v: &[u32]) -> Bilan { Bilan { n: v.len() as u8, total: v.iter().map(|x| *x as u64).sum(), mots: vec![format!("{}", v.len())], reste: v.last().map(|x| Box::new(*x)) } }
impl Bilan { pub fn fusion(mut self, o: &Bilan) -> Bilan { self.total += o.total; self.mots.extend(o.mots.iter().cloned()); self } }
pub fn mesure(f: &dyn Forme) -> f64 { f.aire() + f.double() }
pub fn etiquette(f: &dyn Forme, p: &str) -> String { let s = f.nom(p); format!("<{s}>") }
pub fn agrandit(f: &mut dyn Forme) { f.grandir(2.0) }
pub fn avale(f: Box<dyn Forme>) -> f64 { f.aire() }
pub fn echoue(n: u32) -> u32 { if n % 2 == 1 { panic!("impair {n}") } n / 2 }
pub fn prive() -> u32 { use std::sync::atomic::*; static N: AtomicU32 = AtomicU32::new(0); N.fetch_add(1, Ordering::Relaxed) }
pub struct Garde<'a>(pub &'a mut Vec<u32>);
impl Drop for Garde<'_> { fn drop(&mut self) { self.0.push(99); } }
pub fn sous_garde(v: &mut Vec<u32>, f: &dyn Forme) -> f64 { let _g = Garde(v); f.aire() }
"#;
const MAIN: &str = r#"
use natif::*;
use std::{panic::{catch_unwind, AssertUnwindSafe}, sync::atomic::*, time::*};
static VIVANTS: AtomicI32 = AtomicI32::new(0);
struct Carre(f64);
impl Carre { fn new(c: f64) -> Carre { VIVANTS.fetch_add(1, Ordering::Relaxed); Carre(c) } }
impl Drop for Carre { fn drop(&mut self) { VIVANTS.fetch_sub(1, Ordering::Relaxed); } }
impl Forme for Carre {
    fn aire(&self) -> f64 { if self.0 < 0.0 { std::panic::panic_any(-7i64) } self.0 * self.0 }
    fn nom(&self, p: &str) -> String { format!("{p} carré {}", self.0) }
    fn grandir(&mut self, k: f64) { self.0 *= k; }
}
struct Cercle;
impl Forme for Cercle { fn aire(&self) -> f64 { 3.0 } fn nom(&self, p: &str) -> String { p.to_uppercase() } fn grandir(&mut self, _: f64) {} fn double(&self) -> f64 { 100.0 } }
fn tour() -> String {
    let b = somme(&[1, 2, 3]).fusion(&somme(&[10; 5]));
    let mut c = Carre::new(3.0);
    let avant = mesure(&c);
    agrandit(&mut c);
    let boite = avale(Box::new(Carre::new(5.0)));
    let e: Vec<_> = (3..5).map(|n| catch_unwind(|| echoue(n)).map_err(|e| e.downcast_ref::<String>().cloned())).collect();
    let mut v = vec![1];
    let r = catch_unwind(AssertUnwindSafe(|| sous_garde(&mut v, &Carre::new(-1.0)))).map_err(|e| e.downcast_ref::<i64>().copied());
    let suite = catch_unwind(|| 5).is_ok() && !std::thread::panicking();
    format!("{b:?} {avant} {} {} {} {boite} {e:?} {r:?} {v:?} {suite} {}", mesure(&c), mesure(&Cercle), etiquette(&c, "le"), VIVANTS.load(Ordering::Relaxed) - 1)
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let secs: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let (t, first) = (Instant::now(), tour());
    let mut n = 0;
    while n < 200 || t.elapsed() < Duration::from_secs(secs) {
        let r = tour();
        if r != first { println!("DIFFÉRENT {r}"); return; }
        assert_eq!(prive(), n);
        n += 1;
        if n > 200 { std::thread::sleep(Duration::from_millis(5)); }
    }
    println!("{first}");
}
"#;

fn run(dir: &Path, secs: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--natif", "natif"]).arg(dir).args(["--", secs]).env("KAO_PONT_LOG", "1").env("MALLOC_PERTURB_", "170").output().unwrap()
}

#[test]
fn call_callback_and_panics() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("bridge");
    let _ = std::fs::remove_dir_all(&dir);
    for d in ["app/src", "natif/src"] { std::fs::create_dir_all(dir.join(d)).unwrap(); }
    let package = |n: &str, more: &str| format!("[package]\nname = \"{n}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{more}[workspace]\n");
    std::fs::write(dir.join("app/Cargo.toml"), package("app", "[dependencies]\nnatif = { path = \"../natif\" }\n")).unwrap();
    std::fs::write(dir.join("natif/Cargo.toml"), package("natif", "")).unwrap();
    std::fs::write(dir.join("app/src/main.rs"), MAIN).unwrap();
    std::fs::write(dir.join("natif/src/lib.rs"), LIB).unwrap();
    let app = dir.join("app");
    let native = Command::new("cargo").args(["run", "--offline", "-q", "--", "0"]).current_dir(&app).output().unwrap();
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stderr));
    let text = |v: &[u8]| String::from_utf8_lossy(v).into_owned();
    // Première exécution : les ponts arrivent en cours de route. Deuxième : ils servent dès le premier appel.
    for (turn, secs) in ["6", "0"].into_iter().enumerate() {
        let vm = run(&app, secs);
        let log = text(&vm.stderr);
        assert_eq!(text(&vm.stdout), text(&native.stdout), "passage {turn} : {log}");
        for f in ["somme", "fusion", "mesure", "etiquette", "agrandit", "avale", "echoue", "sous_garde"] { assert!(log.contains(&format!("{f} est maintenant native")), "passage {turn}, {f} : {log}"); }
        assert!(!log.contains("prive est maintenant native"), "{log}");
        assert!(turn == 0 || !log.contains("reste interprétée") || log.contains("statique modifiable N"), "{log}");
    }
}
