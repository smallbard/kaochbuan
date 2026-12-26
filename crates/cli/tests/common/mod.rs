//! Projects made for a test, and `kaochbuan` on them.
#![allow(dead_code, reason = "each test program only uses a part of it")]
use std::{
    borrow::Cow,
    io::{BufRead, BufReader, Read},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::mpsc::{Receiver, channel},
};

/// A folder with its files; it disappears with the test, unless it fails.
pub struct Sample {
    pub dir: PathBuf,
}
impl Drop for Sample {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }
}
impl Sample {
    /// `name`: unique among all the tests, and the same at each run: the cache keeps something for each path.
    pub fn new(name: &str, files: &[(&str, &str)]) -> Sample {
        let s = Sample { dir: Path::new(env!("CARGO_TARGET_TMPDIR")).join(name) };
        // Left by a failure.
        let _ = std::fs::remove_dir_all(&s.dir);
        std::fs::create_dir_all(&s.dir).unwrap();
        for (f, t) in files {
            s.write(f, t);
        }
        s
    }
    /// A single package, a single file.
    pub fn program(name: &str, main: &str) -> Sample {
        Sample::new(name, &[("Cargo.toml", &alone("sample", "")), ("src/main.rs", main)])
    }
    pub fn write(&self, file: &str, text: &str) {
        write(&self.dir.join(file), text);
    }
    /// `kaochbuan` with these arguments, then the folder.
    pub fn kaochbuan(&self, args: &[&str]) -> Command {
        let mut c = kaochbuan();
        c.args(args).arg(&self.dir);
        c
    }
}
/// Writes a file, and creates its folder if needed.
pub fn write(file: &Path, text: &str) {
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}
pub fn append(file: &Path, text: &str) {
    let old = std::fs::read_to_string(file).unwrap();
    std::fs::write(file, old + text).unwrap();
}

/// With its own cache: that of the user stays as it is.
pub fn kaochbuan() -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_kaochbuan"));
    c.env("KAO_CACHE", Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache"));
    c
}

/// Manifest of a package, followed by `more`.
pub fn package(name: &str, more: &str) -> String {
    format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{more}")
}
/// The same, for a package that ignores the workspace of kaochbuan.
pub fn alone(name: &str, more: &str) -> String {
    package(name, &format!("[workspace]\n{more}"))
}

pub fn text(bytes: &[u8]) -> Cow<'_, str> {
    String::from_utf8_lossy(bytes)
}

/// Starts the command, and gives the lines of its two outputs as they come.
pub fn follow(c: &mut Command) -> (Child, Receiver<String>) {
    let mut c = c.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let (tx, lines) = channel();
    for r in [Box::new(c.stdout.take().unwrap()) as Box<dyn Read + Send>, Box::new(c.stderr.take().unwrap())] {
        let tx = tx.clone();
        std::thread::spawn(move || {
            BufReader::new(r).lines().map_while(Result::ok).for_each(|l| {
                let _ = tx.send(l);
            });
        });
    }
    (c, lines)
}
