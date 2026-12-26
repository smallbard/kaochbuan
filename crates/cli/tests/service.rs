//! Programmes lancés par le service : même comportement que sans lui, et worktrees qui partagent une base.
use std::{io::{BufRead, BufReader, Read, Write}, os::unix::process::ExitStatusExt, path::{Path, PathBuf}, process::{Child, Command, Output, Stdio}, sync::mpsc::{Receiver, channel}, time::{Duration, Instant}};

const MAIN: &str = r#"
use std::io::Read;
mod aide;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a[0].as_str() {
        "dit" => {
            let mut t = String::new();
            std::io::stdin().read_to_string(&mut t).unwrap();
            println!("{} | {t} | {:?} | {}", aide::texte(), std::env::var("KAO_ESSAI").ok(), std::env::current_dir().unwrap().display());
            println!("{} | {} | {}", env!("CARGO_MANIFEST_DIR"), include_str!("../note.txt").trim(), aide::lieu());
            std::process::exit(7);
        }
        "abandon" => { unsafe extern "C" { fn raise(s: i32) -> i32; } unsafe { raise(6); } }
        "signal" => { println!("prêt"); std::thread::sleep(std::time::Duration::from_secs(60)); }
        _ => loop { println!("{}", aide::texte()); std::thread::sleep(std::time::Duration::from_millis(20)); },
    }
}
"#;
const AIDE: &str = "pub fn texte() -> &'static str { \"A\" }\npub fn lieu() -> String { std::panic::Location::caller().file().to_owned() }\n";

/// Un dépôt, son cache et donc son service, à lui seul.
struct Repo { dir: PathBuf }
impl Drop for Repo { fn drop(&mut self) { let _ = self.command(&["stop"], &self.dir).output(); let _ = std::fs::remove_dir_all(&self.dir); } }
impl Repo {
    fn new(name: &str) -> Repo {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("service-{name}-{}", std::process::id()));
        let r = Repo { dir };
        let a = r.tree("a");
        std::fs::create_dir_all(a.join("src")).unwrap();
        std::fs::write(a.join("Cargo.toml"), "[package]\nname = \"essai\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
        std::fs::write(a.join("Cargo.lock"), "version = 4\n\n[[package]]\nname = \"essai\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(a.join("note.txt"), "note A\n").unwrap();
        std::fs::write(a.join("src/main.rs"), MAIN).unwrap();
        std::fs::write(a.join("src/aide.rs"), AIDE).unwrap();
        r.git(&["init", "-q"]);
        r.git(&["add", "."]);
        r.git(&["-c", "user.name=essai", "-c", "user.email=essai@example.invalid", "commit", "-q", "-m", "essai"]);
        r
    }
    fn tree(&self, n: &str) -> PathBuf { self.dir.join(n) }
    fn git(&self, a: &[&str]) { assert!(Command::new("git").args(a).current_dir(self.tree("a")).status().unwrap().success()); }
    fn command(&self, a: &[&str], cwd: &Path) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_kaochbuan"));
        c.args(a).current_dir(if cwd.is_dir() { cwd } else { Path::new("/") }).env("KAO_CACHE", self.dir.join("cache")).env("KAO_IDLE", "60").env("KAO_ESSAI", "oui");
        c
    }
    fn say(&self, tree: &str) -> (Output, String) {
        let mut c = self.command(&["run", "--quiet", "--service", ".", "--", "dit"], &self.tree(tree)).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        c.stdin.take().unwrap().write_all(b"entree").unwrap();
        let o = c.wait_with_output().unwrap();
        let t = String::from_utf8_lossy(&o.stdout).into_owned();
        (o, t)
    }
    fn expected(&self, tree: &str, text: &str, note: &str) -> String {
        let d = self.tree(tree).canonicalize().unwrap();
        let d = d.display();
        format!("{text} | entree | Some(\"oui\") | {d}\n{d} | {note} | {d}/src/aide.rs\n")
    }
    fn check(&self, tree: &str, text: &str, note: &str) {
        let (o, t) = self.say(tree);
        assert_eq!(t, self.expected(tree, text, note), "{}", String::from_utf8_lossy(&o.stderr));
        assert_eq!(o.status.code(), Some(7));
    }
    fn bases(&self) -> usize { String::from_utf8_lossy(&self.command(&["list"], &self.dir).output().unwrap().stdout).lines().filter(|l| l.contains(" : base ")).count() }
    fn watch(&self, tree: &str) -> (Kill, Receiver<String>) {
        let mut c = self.command(&["watch", "--no-check", "--service", ".", "--", "boucle"], &self.tree(tree)).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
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
    panic!("« {what} » n'est jamais apparu ; dernière ligne : {last}");
}

#[test]
fn worktrees_share_one_base() {
    let r = Repo::new("partage");
    r.check("a", "A", "note A");
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    r.git(&["worktree", "add", "-q", "--detach", "../c"]);
    // Une source et un fichier de plus : le worktree est une modification de l'autre.
    std::fs::write(r.tree("b/src/aide.rs"), AIDE.replace("\"A\"", "plus::B").replace("pub fn lieu", "#[path = \"plus.rs\"] mod plus;\npub fn lieu")).unwrap();
    std::fs::write(r.tree("b/src/plus.rs"), "pub const B: &str = \"B\";\n").unwrap();
    // Un fichier inclus différent : tout le projet est rechargé.
    std::fs::write(r.tree("c/note.txt"), "note C\n").unwrap();
    std::fs::write(r.tree("c/src/aide.rs"), AIDE.replace("\"A\"", "\"C\"")).unwrap();
    // Un autre manifeste, une dépendance locale de plus et une macro : le graphe change, pas l'identité des fichiers.
    r.git(&["worktree", "add", "-q", "--detach", "../d"]);
    std::fs::create_dir_all(r.tree("d/sous/src")).unwrap();
    std::fs::write(r.tree("d/sous/Cargo.toml"), "[package]\nname = \"sous\"\nversion = \"0.1.0\"\nedition = \"2024\"\n").unwrap();
    std::fs::write(r.tree("d/sous/src/lib.rs"), "pub fn texte() -> &'static str { concat!(\"D\", env!(\"CARGO_PKG_NAME\")) }\n").unwrap();
    std::fs::write(r.tree("d/Cargo.toml"), std::fs::read_to_string(r.tree("a/Cargo.toml")).unwrap() + "[dependencies]\nsous = { path = \"sous\" }\n").unwrap();
    std::fs::write(r.tree("d/Cargo.lock"), "version = 4\n\n[[package]]\nname = \"essai\"\nversion = \"0.1.0\"\ndependencies = [\n \"sous\",\n]\n\n[[package]]\nname = \"sous\"\nversion = \"0.1.0\"\n").unwrap();
    std::fs::write(r.tree("d/src/aide.rs"), AIDE.replace("\"A\"", "{ assert_eq!((genere::G, AUTRE), (5, 6)); sous::texte() }") + "include!(concat!(env!(\"OUT_DIR\"), \"/genere.rs\"));\ninclude!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/src/autre.rs\"));\n").unwrap();
    // Un script de construction écrit le vrai chemin de ce worktree.
    std::fs::write(r.tree("d/build.rs"), "fn main() { let d = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::write(std::env::var(\"OUT_DIR\").unwrap() + \"/genere.rs\", format!(\"#[path = \\\"{d}/src/genere.rs\\\"] mod genere;\")).unwrap(); }\n").unwrap();
    std::fs::write(r.tree("d/src/genere.rs"), "pub const G: u32 = 5;\n").unwrap();
    std::fs::write(r.tree("d/src/autre.rs"), "const AUTRE: u32 = 6;\n").unwrap();
    for _ in 0..2 { r.check("b", "B", "note A"); r.check("c", "C", "note C"); r.check("d", "Dsous", "note A"); r.check("a", "A", "note A"); }
    assert_eq!(r.bases(), 1);
    // La base suit son propre worktree, y compris ce qu'elle avait inclus et le manifeste.
    std::fs::write(r.tree("a/src/aide.rs"), AIDE.replace("\"A\"", "\"A2\"")).unwrap();
    r.check("a", "A2", "note A");
    r.check("b", "B", "note A");
    std::fs::write(r.tree("a/note.txt"), "note A3\n").unwrap();
    r.check("a", "A2", "note A3");
    std::fs::write(r.tree("a/Cargo.toml"), std::fs::read_to_string(r.tree("a/Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    std::fs::write(r.tree("a/src/aide.rs"), AIDE.replace("\"A\"", "if cfg!(feature = \"x\") { \"X\" } else { \"?\" }")).unwrap();
    r.check("a", "X", "note A3");
}

#[test]
fn ends_like_a_process() {
    let r = Repo::new("fins");
    r.check("a", "A", "note A");
    let o = r.command(&["run", "--service", ".", "--", "abandon"], &r.tree("a")).output().unwrap();
    assert_eq!(o.status.signal(), Some(6));
    let mut c = r.command(&["run", "--quiet", "--service", ".", "--", "signal"], &r.tree("a")).stdout(Stdio::piped()).spawn().unwrap();
    // Un autre programme lancé entre-temps ne doit pas garder ouverte la sortie du premier.
    let (_w, lines) = r.watch("a");
    expect(&lines, "A");
    let mut out = BufReader::new(c.stdout.take().unwrap());
    let mut l = String::new();
    out.read_line(&mut l).unwrap();
    assert_eq!(l, "prêt\n");
    unsafe { libc::kill(c.id() as i32, libc::SIGTERM); }
    assert_eq!(out.read_to_string(&mut l).unwrap(), 0);
    assert_eq!(c.wait().unwrap().signal(), Some(15));
}

#[test]
fn sessions_reload_on_their_own() {
    let r = Repo::new("recharge");
    let (_a, a) = r.watch("a");
    expect(&a, "A");
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    let (b_child, b) = r.watch("b");
    expect(&b, "A");
    std::fs::write(r.tree("b/src/aide.rs"), AIDE.replace("\"A\"", "\"B\"")).unwrap();
    expect(&b, "B");
    while let Ok(l) = a.try_recv() { assert_ne!(l, "B"); }
    std::fs::write(r.tree("a/src/aide.rs"), AIDE.replace("\"A\"", "\"A2\"")).unwrap();
    expect(&a, "A2");
    // Un nouveau fichier, puis un changement qui demande un redémarrage.
    std::fs::write(r.tree("b/src/plus.rs"), "pub const N: &str = \"plus\";\n").unwrap();
    std::fs::write(r.tree("b/src/aide.rs"), AIDE.replace("\"A\"", "crate::plus::N")).unwrap();
    std::fs::write(r.tree("b/src/main.rs"), MAIN.replace("mod aide;", "mod aide;\nmod plus;")).unwrap();
    expect(&b, "plus");
    std::fs::write(r.tree("b/note.txt"), "autre\n").unwrap();
    std::fs::write(r.tree("b/src/aide.rs"), AIDE.replace("\"A\"", "\"apres\"")).unwrap();
    expect(&b, "apres");
    drop(b_child);
    assert_eq!(r.bases(), 1);
}

const FUTURS: &str = r#"
use std::{future::Future, pin::{Pin, pin}, task::{Context, Poll, Waker}};
mod aide;
pub struct Cede(bool);
impl Future for Cede { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending } } }
pub fn cede() -> Cede { Cede(false) }
async fn dehors() -> String { let garde = [1u64; 4]; let t = aide::dedans().await; format!("{t} {}", garde.iter().sum::<u64>()) }
// Une fonction en cours garde les futurs qu'elle connaît : `main` ne doit pas en créer.
fn tour() {
    let mut f = pin!(dehors());
    let t = loop { if let Poll::Ready(t) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { break t; } };
    println!("{t}");
}
fn main() {
    let boucle = std::env::args().nth(1).is_some_and(|a| a == "boucle");
    loop {
        tour();
        if !boucle { return; }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}
"#;
/// Un futur contient ceux qu'il attend : sa disposition suit un corps modifié ailleurs, dans la base comme dans une session.
#[test]
fn futures_follow_their_worktree() {
    let r = Repo::new("futurs");
    let inner = |n: usize, t: &str| format!("pub async fn dedans() -> String {{ let t = [7u64; {n}]; crate::cede().await; format!(\"{t} {{}}\", t.iter().sum::<u64>()) }}\n");
    std::fs::write(r.tree("a/src/main.rs"), FUTURS).unwrap();
    std::fs::write(r.tree("a/src/aide.rs"), inner(1, "A")).unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=essai", "-c", "user.email=essai@example.invalid", "commit", "-q", "-m", "futurs"]);
    for t in ["b", "d"] { r.git(&["worktree", "add", "-q", "--detach", &format!("../{t}")]); }
    std::fs::write(r.tree("b/src/aide.rs"), inner(50, "B")).unwrap();
    // Ici, le graphe change aussi.
    std::fs::write(r.tree("d/Cargo.toml"), std::fs::read_to_string(r.tree("a/Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    std::fs::write(r.tree("d/src/aide.rs"), inner(30, "D")).unwrap();
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--quiet", "--service", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
    };
    for _ in 0..2 { run("a", "A 7 4\n"); run("b", "B 350 4\n"); run("d", "D 210 4\n"); }
    for t in ["a", "b", "d"] {
        let (_c, l) = r.watch(t);
        expect(&l, match t { "a" => "A 7 4", "b" => "B 350 4", _ => "D 210 4" });
        std::thread::sleep(Duration::from_millis(500));
        std::fs::write(r.tree(t).join("src/aide.rs"), inner(100, "neuf")).unwrap();
        expect(&l, "neuf 700 4");
        std::fs::write(r.tree(t).join("src/aide.rs"), inner(2, "fin")).unwrap();
        expect(&l, "fin 14 4");
    }
    run("a", "fin 14 4\n");
    assert_eq!(r.bases(), 1);
}

/// La base prépare du code sans les bibliothèques C du projet : ce qu'elle ne trouve pas, la session doit le trouver.
/// Un worktree peut aussi avoir perdu un module que la base connaît.
#[test]
fn prepared_code_leaves_c_to_the_session() {
    let r = Repo::new("c");
    let a = r.tree("a");
    std::fs::write(a.join("build.rs"), "use std::process::Command;\nfn main() {\n    let out = std::env::var(\"OUT_DIR\").unwrap();\n    assert!(Command::new(\"cc\").args([\"-c\", \"-fPIC\", \"-o\"]).arg(format!(\"{out}/triple.o\")).arg(\"triple.c\").status().unwrap().success());\n    assert!(Command::new(\"ar\").arg(\"crs\").args([format!(\"{out}/libtriple.a\"), format!(\"{out}/triple.o\")]).status().unwrap().success());\n    println!(\"cargo::rustc-link-search=native={out}\");\n    println!(\"cargo::rustc-link-lib=static=triple\");\n}\n").unwrap();
    std::fs::write(a.join("triple.c"), "int kao_triple(int x) { return x * 3; }\n").unwrap();
    std::fs::write(a.join("src/main.rs"), "mod aide;\nfn main() { println!(\"{}\", aide::calcule(5)); }\n").unwrap();
    std::fs::write(a.join("src/aide.rs"), "mod plus;\npub fn calcule(x: i32) -> i32 { (plus::OPS.f)(x) }\n").unwrap();
    std::fs::create_dir_all(a.join("src/aide")).unwrap();
    std::fs::write(a.join("src/aide/plus.rs"), "pub struct Ops { pub f: fn(i32) -> i32 }\nunsafe extern \"C\" { fn kao_triple(x: i32) -> i32; }\nconst F: unsafe extern \"C\" fn(i32) -> i32 = kao_triple;\nfn appelle(x: i32) -> i32 { unsafe { F(x) } }\npub static OPS: Ops = Ops { f: appelle };\n").unwrap();
    r.git(&["add", "."]);
    r.git(&["-c", "user.name=essai", "-c", "user.email=essai@example.invalid", "commit", "-q", "-m", "c"]);
    r.git(&["worktree", "add", "-q", "--detach", "../b"]);
    std::fs::remove_dir_all(r.tree("b/src/aide")).unwrap();
    std::fs::write(r.tree("b/src/aide.rs"), "pub struct Autre(pub i32);\npub fn calcule(x: i32) -> i32 { Autre(x + 1).0 }\n").unwrap();
    std::fs::write(r.tree("b/Cargo.toml"), std::fs::read_to_string(a.join("Cargo.toml")).unwrap() + "[features]\ndefault = [\"x\"]\nx = []\n").unwrap();
    let run = |t: &str, want: &str| {
        let o = r.command(&["run", "--quiet", "--service", "."], &r.tree(t)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
    };
    // Le premier programme dit à la base ce qu'elle doit préparer ; elle le fait quand on ne lui demande rien.
    for _ in 0..3 { run("a", "15\n"); std::thread::sleep(Duration::from_millis(1500)); run("b", "6\n"); }
    assert_eq!(r.bases(), 1);
}
