//! Macros procédurales de plusieurs crates, développées en même temps.
use std::{fmt::Write, path::PathBuf, process::Command};

/// Une macro peut se souvenir de ses appels précédents dans la même crate, même si d'autres crates s'en servent en même temps.
#[test]
fn a_macro_remembers_its_crate() {
    const CRATES: usize = 12;
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("macros-{}", std::process::id()));
    let write = |p: &str, t: &str| { let p = dir.join(p); std::fs::create_dir_all(p.parent().unwrap()).unwrap(); std::fs::write(p, t).unwrap(); };
    let (mut deps, mut main, mut want) = ("compte = { path = \"compte\" }\n".to_owned(), "fn main() {\n".to_owned(), String::new());
    write("compte/Cargo.toml", "[package]\nname = \"compte\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\nproc-macro = true\n");
    // `note!(k)` compte les appels de la crate k ; `total!(k)` en donne le nombre.
    write("compte/src/lib.rs", "use proc_macro::TokenStream;\nuse std::{collections::HashMap, sync::Mutex};\nstatic N: Mutex<Option<HashMap<String, u32>>> = Mutex::new(None);\n#[proc_macro] pub fn note(k: TokenStream) -> TokenStream { *N.lock().unwrap().get_or_insert_default().entry(k.to_string()).or_default() += 1; TokenStream::new() }\n#[proc_macro] pub fn total(k: TokenStream) -> TokenStream { format!(\"pub const TOTAL: u32 = {};\", N.lock().unwrap().get_or_insert_default().get(&k.to_string()).copied().unwrap_or(0)).parse().unwrap() }\n");
    for i in 0..CRATES {
        write(&format!("c{i}/Cargo.toml"), &format!("[package]\nname = \"c{i}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\ncompte = {{ path = \"../compte\" }}\n"));
        write(&format!("c{i}/src/lib.rs"), &format!("{}compte::total!(k{i});\n", format!("compte::note!(k{i});\n").repeat(20 + i)));
        writeln!(deps, "c{i} = {{ path = \"c{i}\" }}").unwrap();
        writeln!(main, "    println!(\"{{}}\", c{i}::TOTAL);").unwrap();
        writeln!(want, "{}", 20 + i).unwrap();
    }
    write("Cargo.toml", &format!("[package]\nname = \"essai\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[dependencies]\n{deps}"));
    write("src/main.rs", &(main + "}\n"));
    let o = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(String::from_utf8_lossy(&o.stdout), want, "{}", String::from_utf8_lossy(&o.stderr));
}

/// Un bloc écrit par une macro suit l'édition de la crate qui la définit : c'est elle qui décide si les temporaires
/// de sa dernière expression meurent avant ou après ses variables.
#[test]
fn a_macro_keeps_its_edition() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("edition-{}", std::process::id()));
    let write = |p: &str, t: &str| { let p = dir.join(p); std::fs::create_dir_all(p.parent().unwrap()).unwrap(); std::fs::write(p, t).unwrap(); };
    const MACRO: &str = "#[macro_export] macro_rules! bloc { () => { { let _a = $crate::Dit(\"variable\"); $crate::Dit(\"temporaire\").taille() } } }\npub struct Dit(pub &'static str);\nimpl Dit { pub fn taille(&self) -> usize { self.0.len() } }\nimpl Drop for Dit { fn drop(&mut self) { println!(\"{}\", self.0); } }\n";
    for (n, e) in [("ancienne", "2021"), ("neuve", "2024")] {
        write(&format!("{n}/Cargo.toml"), &format!("[package]\nname = \"{n}\"\nversion = \"0.1.0\"\nedition = \"{e}\"\n"));
        write(&format!("{n}/src/lib.rs"), MACRO);
    }
    write("Cargo.toml", "[package]\nname = \"essai\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[dependencies]\nancienne = { path = \"ancienne\" }\nneuve = { path = \"neuve\" }\n");
    write("src/main.rs", "fn main() { let n = ancienne::bloc!(); println!(\"{n}\"); let n = neuve::bloc!(); println!(\"{n}\"); }\n");
    let o = Command::new(env!("CARGO_BIN_EXE_kaochbuan")).args(["run", "--quiet"]).arg(&dir).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "variable\ntemporaire\n10\ntemporaire\nvariable\n10\n", "{}", String::from_utf8_lossy(&o.stderr));
}
