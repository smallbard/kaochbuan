//! Rechargement d'un programme qui tourne, règle par règle (voir le tableau de l'ADR 0001).
use std::{io::{BufRead, BufReader}, path::PathBuf, process::{Child, Command, Stdio}, sync::mpsc::{Receiver, channel}, time::{Duration, Instant}};

const MAIN: &str = r#"
mod jeu;
fn main() {
    let mut etat = jeu::Etat { n: 0 };
    let f: Box<dyn Fn(u32) -> u32> = jeu::closure(5);
    loop {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| jeu::etape(&mut etat)));
        println!("{} f={}", r.unwrap_or("panique".into()), f(1));
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
"#;
const JEU: &str = r#"
pub struct Etat { pub n: u32 }
const PAS: u32 = 1;
pub fn closure(k: u32) -> Box<dyn Fn(u32) -> u32> { Box::new(move |x| x * k) }
pub fn etape(e: &mut Etat) -> String { e.n += PAS; suffixe(e.n) }
fn suffixe(n: u32) -> String { format!("v1 {}", n * 0) }
"#;

struct Live { dir: PathBuf, child: Child, lines: Receiver<String> }
impl Drop for Live { fn drop(&mut self) { let _ = self.child.kill(); let _ = self.child.wait(); let _ = std::fs::remove_dir_all(&self.dir); } }
impl Live {
    fn start(name: &str, main: &str, jeu: &str) -> Live {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("reload-{name}-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"live\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
        std::fs::write(dir.join("src/main.rs"), main).unwrap();
        std::fs::write(dir.join("src/jeu.rs"), jeu).unwrap();
        let mut child = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["watch", "--no-check"]).arg(&dir).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let (tx, lines) = channel();
        let (out, err) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
        let t = tx.clone();
        std::thread::spawn(move || BufReader::new(out).lines().map_while(Result::ok).for_each(|l| { let _ = t.send(l); }));
        std::thread::spawn(move || BufReader::new(err).lines().map_while(Result::ok).for_each(|l| { let _ = tx.send(l); }));
        Live { dir, child, lines }
    }
    fn expect(&self, what: &str) {
        let end = Instant::now() + Duration::from_secs(60);
        let mut seen = vec![];
        while let Ok(l) = self.lines.recv_timeout(end.saturating_duration_since(Instant::now())) {
            if l.contains(what) { return; }
            assert!(!l.contains("redémarrage") || what.contains("v6 9"), "« {l} » en attendant « {what} »");
            if std::env::var_os("KAO_TEST_LOG").is_some() { eprintln!("{l}"); }
            seen.push(l);
        }
        panic!("« {what} » n'est jamais apparu ; dernières lignes : {:#?}", &seen[seen.len().saturating_sub(8)..]);
    }
    fn save(&self, text: &str) { self.write("jeu.rs", text); }
    fn write(&self, file: &str, text: &str) { std::fs::write(self.dir.join("src").join(file), text).unwrap(); }
}

#[test]
fn every_rule_of_the_table() {
    let p = Live::start("regles", MAIN, JEU);
    p.expect("v1 0 f=5");
    // Corps.
    let mut s = JEU.replace("v1", "v2");
    p.save(&s);
    p.expect("v2 0 f=5");
    // Signature, avec l'appelant.
    s = s.replace("fn suffixe(n: u32)", "fn suffixe(n: u64)").replace("suffixe(e.n)", "suffixe(e.n as u64)").replace("v2", "v3");
    p.save(&s);
    p.expect("v3 0 f=5");
    // Constante.
    s = s.replace("PAS: u32 = 1", "PAS: u32 = 0").replace("n * 0", "{ let _ = n; PAS + 7 }");
    p.save(&s);
    p.expect("v3 7 f=5");
    s = s.replace("PAS: u32 = 0", "PAS: u32 = 2");
    p.save(&s);
    p.expect("v3 9 f=5");
    // La closure existante garde son code et ses captures.
    s = s.replace("move |x| x * k", "{ let z = 1u64; move |x| x + k + z as u32 }").replace("v3", "v4");
    p.save(&s);
    p.expect("v4 9 f=5");
    // Une erreur de type panique à l'appel, une erreur de syntaxe laisse la version précédente.
    p.save(&s.replace("format!(", "n.inexistante("));
    p.expect("panique f=5");
    p.save("fn f( {");
    p.expect("la version précédente continue");
    p.expect("panique f=5");
    p.save(&s.replace("v4", "v5"));
    p.expect("v5 9 f=5");
    // Un type modifié redémarre le programme, qui prend alors la nouvelle closure.
    p.save(&s.replace("pub n: u32", "pub n: u32, pub m: Option<u8>").replace("v4", "v6"));
    p.expect("redémarrage : le type Etat a changé");
    std::fs::write(p.dir.join("src/main.rs"), MAIN.replace("n: 0", "n: 0, m: None")).unwrap();
    p.expect("v6 9 f=7");
}

/// Compte ses tours : un redémarrage le remettrait à zéro.
const TOURS: &str = r#"
mod jeu;
fn main() { for n in 0.. { println!("{} {}", std::panic::catch_unwind(jeu::etape).unwrap_or("panique".into()), if n > 20 { "suite" } else { "debut" }); std::thread::sleep(std::time::Duration::from_millis(20)); } }
"#;

#[test]
fn functions_come_and_go() {
    let base = r#"
pub mod dedans { pub fn g() -> u32 { 4 } }
struct S;
trait T { fn t(&self) -> u32 { 1 } }
impl S { fn a(&self) -> u32 { 1 } fn b(&self) -> u32 { 2 } }
impl T for S { fn t(&self) -> u32 { 3 } }
const fn k() -> u32 { 5 }
macro_rules! fait { ($n:ident) => { fn $n() -> u32 { 6 } } }
fait!(m);
// Beaucoup de drapeaux de destruction : son IL doit être le même à chaque traduction.
fn temoin(c: bool) -> usize { let (a, b, d) = ((String::new(), String::new()), (vec![1], Some(String::new())), Box::new((String::new(), vec![0]))); if c { drop(a.1); drop(b.0); drop(d.1); } else { drop(a.0); drop(b.1); drop(d.0); } 0 }
pub fn etape() -> String { temoin(true); fn interne() -> u32 { 7 } let d: &dyn T = &S; suffixe(&[dedans::g(), S.a(), S.b(), d.t(), k(), m(), interne()]) }
fn suffixe(n: &[u32]) -> String { let f = |x: &u32| x + 0; format!("v1 {:?}", n.iter().map(f).collect::<Vec<_>>()) }
"#;
    let p = Live::start("fonctions", TOURS, base);
    p.expect("v1 [4, 1, 2, 3, 5, 6, 7] suite");
    // Renommée avec son appelant, fermeture comprise.
    let mut s = base.replace("suffixe", "autre").replace("v1", "v2");
    p.save(&s);
    p.expect(") : etape");
    p.expect("v2 [4, 1, 2, 3, 5, 6, 7] suite");
    // Méthodes, module, constante, macro et fonction interne.
    for (from, to, seen) in [("S.a()", "S.c()", "v3 ["), ("dedans", "dehors", "v4 ["), ("k()", "kk()", "v5 ["), ("(m)", "(mm)", "v6 ["), ("interne", "locale", "v7 [")] {
        s = s.replace(from, to).replace("fn a(", if from == "S.a()" { "fn c(" } else { "fn a(" }).replace(" m()", if from == "(m)" { " mm()" } else { " m()" });
        let old = format!("v{}", seen[1..2].parse::<u32>().unwrap() - 1);
        s = s.replace(&old, &seen[..2]);
        p.save(&s);
        p.expect(&format!("{seen}4, 1, 2, 3, 5, 6, 7] suite"));
    }
    // Une méthode de trait retirée laisse la place à celle par défaut.
    s = s.replace("impl T for S { fn t(&self) -> u32 { 3 } }", "impl T for S {}").replace("v7", "v8");
    p.save(&s);
    p.expect("v8 [4, 1, 2, 1, 5, 6, 7] suite");
    // Retirée alors qu'on l'appelle encore, puis remise.
    p.save(s.split("fn autre").next().unwrap());
    p.expect("panique suite");
    p.save(&s.replace("v8", "v9"));
    p.expect("v9 [4, 1, 2, 1, 5, 6, 7] suite");
}

#[test]
fn files_come_and_go() {
    let base = "pub fn etape() -> String { format!(\"v1\") }";
    let p = Live::start("fichiers", TOURS, base);
    p.expect("v1 suite");
    // Sans `mod`, un fichier n'a aucun effet.
    p.write("score.rs", "pub struct Score(pub u32); pub fn score() -> Score { Score(1) }");
    p.expect("aucun `mod` ne mène à");
    p.save("#[path = \"score.rs\"] mod score; pub fn etape() -> String { format!(\"v2 {}\", score::score().0) }");
    p.expect("v2 1 suite");
    // Le nouveau fichier se recharge comme un autre.
    p.write("score.rs", "pub struct Score(pub u32); pub fn score() -> Score { Score(2) }");
    p.expect("v2 2 suite");
    // Son `mod` retiré, le type `Score` disparaît.
    p.save(base);
    p.expect("redémarrage : un type utilisé a disparu");
    p.expect("v1 suite");
    // `mod` d'abord, fichier ensuite, dans un nouveau dossier.
    p.save("mod bonus; pub fn etape() -> String { format!(\"v3 {}\", bonus::n()) }");
    p.expect("panique suite");
    std::fs::create_dir(p.dir.join("src/jeu")).unwrap();
    p.write("jeu/bonus.rs", "pub fn n() -> u32 { 3 }");
    p.expect("v3 3 suite");
    // Renommage du fichier, puis du dossier entier et retour.
    p.save("mod prime; pub fn etape() -> String { format!(\"v4 {}\", prime::n()) }");
    std::fs::rename(p.dir.join("src/jeu/bonus.rs"), p.dir.join("src/jeu/prime.rs")).unwrap();
    p.expect("v4 3 suite");
    std::fs::rename(p.dir.join("src/jeu"), p.dir.join("src/ailleurs")).unwrap();
    p.expect("panique suite");
    std::fs::rename(p.dir.join("src/ailleurs"), p.dir.join("src/jeu")).unwrap();
    p.expect("v4 3 suite");
    // Suppression.
    std::fs::remove_file(p.dir.join("src/jeu/prime.rs")).unwrap();
    p.expect("panique suite");
    p.save(&base.replace("v1", "v5"));
    p.expect("v5 suite");
    // Une erreur de syntaxe ailleurs ne fait pas perdre un fichier modifié en même temps.
    p.write("jeu/nouveau.rs", "pub fn n() -> u32 { 6 }");
    p.save("mod nouveau; pub fn etape() -> String { ");
    p.expect("la version précédente continue");
    p.save("mod nouveau; pub fn etape() -> String { format!(\"v6 {}\", nouveau::n()) }");
    p.expect("v6 6 suite");
}

/// Des récursions compilées en code machine, en cours dans quatre threads au moment des rechargements.
#[test]
fn compiled_calls_are_replaced() {
    let main = r#"
mod jeu;
fn main() {
    for _ in 0..3 { std::thread::spawn(|| loop { std::hint::black_box(jeu::etape()); }); }
    loop { println!("{}", jeu::etape()); std::thread::sleep(std::time::Duration::from_millis(5)); }
}
"#;
    let jeu = |v: u32, k: u64| format!(r#"
trait Q {{ fn q(&self, n: u64) -> u64; }}
struct A; struct B;
impl Q for A {{ fn q(&self, n: u64) -> u64 {{ feuille(n) }} }}
impl Q for B {{ fn q(&self, n: u64) -> u64 {{ feuille(n) + {k} - {k} }} }}
fn feuille(n: u64) -> u64 {{ let mut s = 0; let mut i = 0; while i < n % 3 + 1 {{ s += {k}; i += 1; }} s / (n % 3 + 1) }}
fn arbre(n: u64, q: &[&dyn Q; 2]) -> u64 {{ if n == 0 {{ q[0].q(n) }} else {{ let a = arbre(n - 1, q); let b = arbre(n - 1, q); if n % 2 == 0 {{ a.max(b) }} else {{ q[(n % 2) as usize].q(n) }} }} }}
pub fn etape() -> String {{ format!("v{v} {{}}", arbre(9, &[&A, &B])) }}
"#);
    let p = Live::start("appels", main, &jeu(1, 1));
    p.expect("v1 1");
    for i in 2..12u32 {
        // Le temps que le code machine soit en place.
        std::thread::sleep(Duration::from_millis(150));
        p.save(&jeu(i, i as u64 * 7));
        p.expect(&format!("v{i} {}", i * 7));
    }
}

/// Une tâche qui dure, et un futur neuf à chaque tour.
const ASYNC: &str = r#"
mod jeu;
use std::{future::Future, pin::{Pin, pin}, task::{Context, Poll, Waker}};
fn step<F: Future + ?Sized>(f: Pin<&mut F>) -> Option<F::Output> { match f.poll(&mut Context::from_waker(Waker::noop())) { Poll::Ready(v) => Some(v), Poll::Pending => None } }
fn run<F: Future>(f: F) -> F::Output { let mut f = pin!(f); loop { if let Some(v) = step(f.as_mut()) { return v; } } }
fn main() {
    let mut tache = Box::pin(jeu::tache());
    let mut objet: Pin<Box<dyn Future<Output = u32>>> = Box::pin(jeu::objet());
    let mut suspendu = Some(Box::pin(jeu::etape(0)));
    let _ = step(suspendu.as_mut().unwrap().as_mut());
    let _ = step(objet.as_mut());
    for n in 0.. {
        let _ = step(tache.as_mut()); let _ = step(objet.as_mut());
        let r = std::panic::catch_unwind(|| run(jeu::etape(n))).unwrap_or("panique".into());
        println!("{r} | {}", if n > 20 { "suite" } else { "debut" });
        if n == 60 { let mut f = suspendu.take().unwrap(); while let Some(()) = None { } println!("ancien {}", loop { if let Some(v) = step(f.as_mut()) { break v; } }); }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
"#;
const ASYNC_JEU: &str = r#"
use std::{future::Future, pin::Pin, task::{Context, Poll}};
pub struct Cede(bool);
impl Future for Cede { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
pub fn cede() -> Cede { Cede(false) }
struct Fin(&'static str);
impl Drop for Fin { fn drop(&mut self) { if self.0.len() > 100 { println!("{}", self.0); } } }
pub async fn tache() { let _f = Fin("t"); let mut n = 0u64; loop { n = interne(n).await; let s = texte(n); if n % 10 == 0 { println!("tâche {s}"); } cede().await; } }
async fn interne(n: u64) -> u64 { let _f = Fin("i"); cede().await; n + 1 }
fn texte(n: u64) -> String { format!("t1 {}", n * 0) }
pub async fn objet() -> u32 { let _f = Fin("o"); loop { interne(3).await; println!("objet"); } }
pub async fn etape(n: u64) -> String { let a = milieu(n).await; cede().await; a + "!" }
async fn milieu(n: u64) -> String { let _f = Fin("m"); cede().await; format!("v1 {}", n * 0) }
"#;

#[test]
fn async_bodies() {
    let p = Live::start("async", ASYNC, ASYNC_JEU);
    p.expect("tâche t1 0");
    p.expect("v1 0! | suite");
    // Une fonction ordinaire change aussi pour les futurs qui existent.
    let mut s = ASYNC_JEU.replace("t1", "t2");
    p.save(&s);
    p.expect("tâche t2 0");
    // Un corps attendu par d'autres, avec une disposition plus grande : les nouveaux futurs changent.
    s = s.replace("cede().await; format!(\"v1 {}\", n * 0)", "let t = [n; 40]; cede().await; format!(\"v2 {}\", t.len())");
    p.save(&s);
    p.expect("l'ancien code de milieu");
    p.expect("v2 40! | suite");
    p.expect("tâche t2 0");
    // Le futur suspendu depuis le début finit sur l'ancien code.
    p.expect("ancien v1 0!");
    // `interne` est attendue par une tâche qui ne finit jamais : celle-ci garde l'ancienne version.
    s = s.replace("cede().await; n + 1", "let t = [n; 9]; cede().await; cede().await; t[8] + 1000").replace("t2", "t3");
    p.save(&s);
    p.expect("l'ancien code de interne");
    p.expect("tâche t3 0");
    p.expect("objet");
    // Erreur de type, puis retour.
    p.save(&s.replace("t.len())", "t.inexistante())"));
    p.expect("panique | suite");
    p.save(&s.replace("v2", "v3"));
    p.expect("v3 40! | suite");
    p.expect("tâche t3 0");
}

/// Des threads lancent des programmes sans arrêt, avec du code de la VM dans le fils, pendant les rechargements.
const FILS: &str = r#"
mod jeu;
use std::{thread, time::Duration};
fn main() {
    // Des threads lancent des programmes sans arrêt pendant les rechargements.
    for k in 0..4 { thread::spawn(move || loop { println!("fond{k} {}", jeu::fils(k)); }); }
    thread::spawn(|| loop { println!("long {}", jeu::long()); });
    for n in 0.. { println!("{} {}", jeu::etape(), if n > 20 { "suite" } else { "debut" }); thread::sleep(Duration::from_millis(20)); }
}
"#;
const LANCE: &str = r#"
use std::{io::Write, os::unix::process::CommandExt, process::Command};
fn texte(c: &mut Command) -> String { String::from_utf8(c.output().unwrap().stdout).unwrap().trim().replace('\n', "+") }
pub fn etape() -> String { texte(Command::new("sh").args(["-c", "echo $A"]).env("A", "v1")) }
fn dans_le_fils() -> String { format!("fils-{}", "v1") }
// Sans passer par `stdout()` : un autre thread peut en tenir le verrou au moment du `fork`, et le fils se bloquerait, comme en natif.
pub fn fils(k: u32) -> String { unsafe { texte(Command::new("echo").arg(k.to_string()).pre_exec(|| { std::mem::ManuallyDrop::new(<std::fs::File as std::os::fd::FromRawFd>::from_raw_fd(1)).write_all((dans_le_fils() + "\n").as_bytes()) })) } }
pub fn long() -> String { texte(Command::new("sh").args(["-c", "sleep 1; echo fini-v1"])) }
"#;

#[test]
fn commands_keep_running_across_reloads() {
    let p = Live::start("commandes", FILS, LANCE);
    p.expect("v1 suite");
    for n in 2..8 {
        p.save(&LANCE.replace("v1", &format!("v{n}")));
        p.expect(&format!("v{n} suite"));
        // Aucun thread n'est resté bloqué, et chacun prend le nouveau code.
        for k in 0..4 { p.expect(&format!("fond{k} fils-v{n}+{k}")); }
    }
    p.expect("long fini-v7");
}

/// Le programme gère lui-même Ctrl-C et se termine : la surveillance aussi, au lieu d'attendre une modification.
#[test]
fn a_handled_signal_ends_the_watch() {
    let main = r#"
mod jeu;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
static FIN: AtomicBool = AtomicBool::new(false);
extern "C" fn fin(_: i32) { FIN.store(true, SeqCst); }
unsafe extern "C" { fn signal(s: i32, h: usize) -> usize; }
fn main() {
    unsafe { signal(2, fin as *const () as usize); }
    println!("{}", jeu::pret());
    while !FIN.load(SeqCst) { std::thread::sleep(std::time::Duration::from_millis(10)); }
    println!("au revoir");
}
"#;
    let mut p = Live::start("signal", main, "pub fn pret() -> &'static str { \"pret\" }\n");
    p.expect("pret");
    unsafe { libc::kill(p.child.id() as i32, libc::SIGINT); }
    p.expect("au revoir");
    assert_eq!(p.child.wait().unwrap().code(), Some(130));
}

/// Une erreur de la machine dans un thread du programme s'affiche et arrête le programme, qui sinon l'attendrait.
#[test]
fn an_error_in_a_thread_is_reported() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("thread-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"essai\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
    std::fs::write(dir.join("src/main.rs"), "unsafe extern \"C\" { fn kao_absente(); }\nfn main() { let (t, r) = std::sync::mpsc::channel::<u32>(); let garde = t.clone(); std::thread::spawn(move || { unsafe { kao_absente() }; t.send(1).unwrap(); }); println!(\"{:?}\", r.recv()); drop(garde); }\n").unwrap();
    let mut c = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet", "--no-check"]).arg(&dir).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().unwrap();
    let end = Instant::now() + Duration::from_secs(60);
    let code = loop { if let Some(s) = c.try_wait().unwrap() { break s.code(); } if Instant::now() > end { let _ = c.kill(); break None; } std::thread::sleep(Duration::from_millis(20)); };
    let mut text = String::new();
    std::io::Read::read_to_string(&mut c.stderr.take().unwrap(), &mut text).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("arrêt d'un thread") && text.contains("kao_absente"), "{text}");
}
