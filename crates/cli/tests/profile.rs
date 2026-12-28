//! What the development profile of cargo changes in the program.
mod common;

use std::process::Command;

use common::{Sample, alone, package, text};

const MAIN: &str = r##"
fn main() {
    let fails = std::panic::catch_unwind(|| debug_assert!(std::hint::black_box(false))).is_err();
    println!("{} {} {fails}", cfg!(debug_assertions), dep::on());
}
#[cfg(debug_assertions)] #[test] fn with() {}
#[cfg(not(debug_assertions))] #[test] fn without() {}
"##;

/// The same thing as cargo, for each crate.
#[test]
fn debug_assertions_as_cargo() {
    let cases = [
        ("default", "", "", "true true true\n"),
        ("package", "[profile.dev.package.dep]\ndebug-assertions = false\n", "", "true false true\n"),
        ("profile", "[profile.dev]\ndebug-assertions = false\n", "", "false false false\n"),
        ("config", "", "[profile.dev]\ndebug-assertions = false\n", "false false false\n"),
    ];
    std::thread::scope(|s| {
        for (name, manifest, config, want) in cases {
            s.spawn(move || {
                let p = Sample::new(
                    &format!("profile-{name}"),
                    &[
                        (
                            "Cargo.toml",
                            &alone("sample", &format!("[dependencies]\ndep = {{ path = \"dep\" }}\n{manifest}")),
                        ),
                        (".cargo/config.toml", config),
                        ("dep/Cargo.toml", &package("dep", "")),
                        ("dep/src/lib.rs", "pub fn on() -> bool { cfg!(debug_assertions) }\n"),
                        ("src/main.rs", MAIN),
                    ],
                );
                let native = Command::new("cargo")
                    .args(["run", "--offline", "--quiet"])
                    .env("CARGO_TARGET_DIR", p.dir.join("target"))
                    .current_dir(&p.dir)
                    .output()
                    .unwrap();
                assert_eq!(text(&native.stdout), want, "{name}: {}", text(&native.stderr));
                let o = common::kaochbuan().args(["run", "--quiet", "."]).current_dir(&p.dir).output().unwrap();
                assert_eq!(text(&o.stdout), want, "{name}: {}", text(&o.stderr));
                assert!(!text(&o.stderr).contains("`debug_assertions`"), "{name}: {}", text(&o.stderr));
                let o = common::kaochbuan().args(["test", "--no-check"]).current_dir(&p.dir).output().unwrap();
                let test = if want.starts_with("true") { "test with ... ok" } else { "test without ... ok" };
                assert!(text(&o.stdout).contains(test), "{name}: {}", text(&o.stdout));
            });
        }
    });
}
