//! Procedural macros of several crates, expanded at the same time.
use std::{fmt::Write, path::PathBuf, process::Command};

/// A macro can remember its previous calls in the same crate, even if other crates use it at the same time.
#[test]
fn a_macro_remembers_its_crate() {
    const CRATES: usize = 12;
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("macros-{}", std::process::id()));
    let write = |p: &str, t: &str| { let p = dir.join(p); std::fs::create_dir_all(p.parent().unwrap()).unwrap(); std::fs::write(p, t).unwrap(); };
    let (mut deps, mut main, mut want) = ("counting = { path = \"counting\" }\n".to_owned(), "fn main() {\n".to_owned(), String::new());
    write("counting/Cargo.toml", "[package]\nname = \"counting\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\nproc-macro = true\n");
    // `note!(k)` counts the calls of crate k; `total!(k)` gives their number.
    write("counting/src/lib.rs", "use proc_macro::TokenStream;\nuse std::{collections::HashMap, sync::Mutex};\nstatic N: Mutex<Option<HashMap<String, u32>>> = Mutex::new(None);\n#[proc_macro] pub fn note(k: TokenStream) -> TokenStream { *N.lock().unwrap().get_or_insert_default().entry(k.to_string()).or_default() += 1; TokenStream::new() }\n#[proc_macro] pub fn total(k: TokenStream) -> TokenStream { format!(\"pub const TOTAL: u32 = {};\", N.lock().unwrap().get_or_insert_default().get(&k.to_string()).copied().unwrap_or(0)).parse().unwrap() }\n");
    for i in 0..CRATES {
        write(&format!("c{i}/Cargo.toml"), &format!("[package]\nname = \"c{i}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\ncounting = {{ path = \"../counting\" }}\n"));
        write(&format!("c{i}/src/lib.rs"), &format!("{}counting::total!(k{i});\n", format!("counting::note!(k{i});\n").repeat(20 + i)));
        writeln!(deps, "c{i} = {{ path = \"c{i}\" }}").unwrap();
        writeln!(main, "    println!(\"{{}}\", c{i}::TOTAL);").unwrap();
        writeln!(want, "{}", 20 + i).unwrap();
    }
    write("Cargo.toml", &format!("[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[dependencies]\n{deps}"));
    write("src/main.rs", &(main + "}\n"));
    let o = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
}

/// A block written by a macro follows the edition of the crate that defines it: that edition decides whether the
/// temporaries of its last expression die before or after its variables.
#[test]
fn a_macro_keeps_its_edition() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("edition-{}", std::process::id()));
    let write = |p: &str, t: &str| { let p = dir.join(p); std::fs::create_dir_all(p.parent().unwrap()).unwrap(); std::fs::write(p, t).unwrap(); };
    const MACRO: &str = "#[macro_export] macro_rules! block { () => { { let _a = $crate::Say(\"variable\"); $crate::Say(\"temporary\").size() } } }\npub struct Say(pub &'static str);\nimpl Say { pub fn size(&self) -> usize { self.0.len() } }\nimpl Drop for Say { fn drop(&mut self) { println!(\"{}\", self.0); } }\n";
    for (n, e) in [("older", "2021"), ("newer", "2024")] {
        write(&format!("{n}/Cargo.toml"), &format!("[package]\nname = \"{n}\"\nversion = \"0.1.0\"\nedition = \"{e}\"\n"));
        write(&format!("{n}/src/lib.rs"), MACRO);
    }
    write("Cargo.toml", "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[dependencies]\nolder = { path = \"older\" }\nnewer = { path = \"newer\" }\n");
    write("src/main.rs", "fn main() { let n = older::block!(); println!(\"{n}\"); let n = newer::block!(); println!(\"{n}\"); }\n");
    let o = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "variable\ntemporary\n9\ntemporary\nvariable\n9\n", "{}", String::from_utf8_lossy(&o.stderr));
}
