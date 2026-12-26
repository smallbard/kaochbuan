//! The whole corpus must give the same results as native code, before and after optimization.
use std::{path::Path, process::Command};

#[test]
fn corpus() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("conformance");
    let o = Command::new(env!("CARGO_BIN_EXE_rust-vm-bench")).arg("exact").arg(corpus).output().unwrap();
    // Only what went wrong: the detail follows the name of the case.
    let text = String::from_utf8_lossy(&o.stdout);
    let bad: Vec<&str> = text.lines().filter(|l| !l.trim_start().starts_with("identical")).collect();
    assert!(o.status.success(), "{}\n{}", bad.join("\n"), String::from_utf8_lossy(&o.stderr));
}
