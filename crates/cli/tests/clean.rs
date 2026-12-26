//! The cache shared by all projects: what is built there, and `kaochbuan clean`.
mod common;

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    time::Duration,
};

use common::{Sample, alone, follow, kaochbuan, text};

/// Build script with C code, so that both calls of cargo take place.
const BUILD: &str = r#"
use std::process::Command;
fn main() {
    let out = std::env::var("OUT_DIR").unwrap();
    assert!(Command::new("cc").args(["-c", "-fPIC", "-o"]).arg(format!("{out}/six.o")).arg("six.c").status().unwrap().success());
    assert!(Command::new("ar").arg("crs").args([format!("{out}/libsix.a"), format!("{out}/six.o")]).status().unwrap().success());
    println!("cargo::rustc-link-search=native={out}");
    println!("cargo::rustc-link-lib=static=six");
}
"#;
const MAIN: &str = "unsafe extern \"C\" { fn six() -> i32; }\nfn main() { println!(\"{}\", unsafe { six() }); if std::env::args().count() > 1 { std::thread::sleep(std::time::Duration::from_secs(60)); } }\n";

struct Trial(Sample);
impl Drop for Trial {
    fn drop(&mut self) {
        self.run(&["stop"]);
    }
}
impl Trial {
    fn command(&self, args: &[&str]) -> Command {
        let mut c = kaochbuan();
        c.args(args).current_dir(self.0.dir.join("app")).env("KAO_CACHE", self.cache());
        c
    }
    fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }
    fn cache(&self) -> PathBuf {
        self.0.dir.join("cache")
    }
}
/// Executables of the build scripts. Cargo can give two names to the same file.
fn scripts(dir: &Path, found: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            scripts(&p, found);
        } else if std::fs::read(&p).is_ok_and(|b| b.starts_with(b"\x7fELF"))
            && p.file_name().is_some_and(|n| n.to_string_lossy().replace('-', "_").starts_with("build_script"))
        {
            found.push(p);
        }
    }
}

fn clean_spares_what_is_used(mode: &str, options: &[&str]) {
    let t = Trial(Sample::new(
        &format!("clean-{mode}"),
        &[
            ("app/Cargo.toml", &alone("app", "")),
            ("app/build.rs", BUILD),
            ("app/six.c", "int six(void) { return 6; }\n"),
            ("app/src/main.rs", MAIN),
            // The folder that `KAO_CACHE` names can contain something else.
            ("cache/mine.txt", "mine"),
        ],
    ));
    let clean = || {
        let o = t.run(&["clean"]);
        (o.status.success(), text(&o.stderr).into_owned())
    };
    assert!(matches!(clean(), (true, l) if l.contains("nothing to delete")));

    let (mut child, lines) = follow(&mut t.command(&[&["run", "--no-check"], options, &["--", "wait"]].concat()));
    while lines.recv_timeout(Duration::from_secs(60)).expect("a program that starts") != "6" {}
    let (ok, log) = clean();
    assert!(!ok && log.contains("is in use"), "{log}");
    assert!(t.cache().join("cargo").exists());

    let mut found = vec![];
    scripts(&t.cache().join("cargo"), &mut found);
    assert!(!found.is_empty());
    for p in &found {
        let s = Command::new("readelf").arg("-SW").arg(p).output().unwrap();
        assert!(s.status.success() && !text(&s.stdout).contains(".symtab"), "{} has symbols", p.display());
    }
    // Built only once: both calls of cargo have the same settings.
    let mut names: Vec<_> = found.iter().map(|p| p.parent().unwrap()).collect();
    names.dedup();
    assert_eq!(names.len(), 1, "{found:#?}");

    let _ = child.kill();
    let _ = child.wait();
    t.run(&["stop"]);
    // The processes end a little after.
    let mut last = clean();
    for _ in 0..100 {
        if last.0 {
            break;
        }
        std::thread::sleep(Duration::from_millis(100));
        last = clean();
    }
    assert!(last.0 && last.1.contains("deleted"), "{}", last.1);
    for d in ["cargo", "c", "out", "profiles"] {
        assert!(!t.cache().join(d).exists(), "{d}");
    }
    assert_eq!(std::fs::read_to_string(t.cache().join("mine.txt")).unwrap(), "mine");
    let again = t.run(&[&["run", "--no-check"], options].concat());
    assert_eq!(text(&again.stdout), "6\n", "{}", text(&again.stderr));
}
#[test]
fn clean_spares_a_program() {
    clean_spares_what_is_used("program", &[]);
}
#[test]
fn clean_spares_the_service() {
    clean_spares_what_is_used("service", &["--service"]);
}
