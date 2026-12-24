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
    fn start() -> Live {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("reload-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"live\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
        std::fs::write(dir.join("src/main.rs"), MAIN).unwrap();
        std::fs::write(dir.join("src/jeu.rs"), JEU).unwrap();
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
            seen.push(l);
        }
        panic!("« {what} » n'est jamais apparu ; dernières lignes : {:#?}", &seen[seen.len().saturating_sub(8)..]);
    }
    fn save(&self, text: &str) { std::fs::write(self.dir.join("src/jeu.rs"), text).unwrap(); }
}

#[test]
fn every_rule_of_the_table() {
    let p = Live::start();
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
