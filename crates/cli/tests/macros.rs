//! Procedural macros of several crates, expanded at the same time.
mod common;

use std::fmt::Write;

use common::{Sample, alone, package, text};

/// A macro can remember its previous calls in the same crate, even if other crates use it at the same time.
#[test]
fn a_macro_remembers_its_crate() {
    const CRATES: usize = 12;
    let p = Sample::new("macros", &[]);
    let (mut deps, mut main, mut want) =
        ("counting = { path = \"counting\" }\n".to_owned(), "fn main() {\n".to_owned(), String::new());
    p.write("counting/Cargo.toml", &package("counting", "[lib]\nproc-macro = true\n"));
    // `note!(k)` counts the calls of crate k; `total!(k)` gives their number.
    p.write("counting/src/lib.rs", "use proc_macro::TokenStream;\nuse std::{collections::HashMap, sync::Mutex};\nstatic N: Mutex<Option<HashMap<String, u32>>> = Mutex::new(None);\n#[proc_macro] pub fn note(k: TokenStream) -> TokenStream { *N.lock().unwrap().get_or_insert_default().entry(k.to_string()).or_default() += 1; TokenStream::new() }\n#[proc_macro] pub fn total(k: TokenStream) -> TokenStream { format!(\"pub const TOTAL: u32 = {};\", N.lock().unwrap().get_or_insert_default().get(&k.to_string()).copied().unwrap_or(0)).parse().unwrap() }\n");
    for i in 0..CRATES {
        p.write(
            &format!("c{i}/Cargo.toml"),
            &package(&format!("c{i}"), "[dependencies]\ncounting = { path = \"../counting\" }\n"),
        );
        p.write(
            &format!("c{i}/src/lib.rs"),
            &format!("{}counting::total!(k{i});\n", format!("counting::note!(k{i});\n").repeat(20 + i)),
        );
        writeln!(deps, "c{i} = {{ path = \"c{i}\" }}").unwrap();
        writeln!(main, "    println!(\"{{}}\", c{i}::TOTAL);").unwrap();
        writeln!(want, "{}", 20 + i).unwrap();
    }
    p.write("Cargo.toml", &alone("sample", &format!("[dependencies]\n{deps}")));
    p.write("src/main.rs", &(main + "}\n"));
    let o = p.kaochbuan(&["run", "--quiet"]).output().unwrap();
    assert_eq!(text(&o.stdout), want, "{}", text(&o.stderr));
}

/// A block written by a macro follows the edition of the crate that defines it: that edition decides whether the
/// temporaries of its last expression die before or after its variables.
#[test]
fn a_macro_keeps_its_edition() {
    let p = Sample::new("edition", &[]);
    const MACRO: &str = "#[macro_export] macro_rules! block { () => { { let _a = $crate::Say(\"variable\"); $crate::Say(\"temporary\").size() } } }\npub struct Say(pub &'static str);\nimpl Say { pub fn size(&self) -> usize { self.0.len() } }\nimpl Drop for Say { fn drop(&mut self) { println!(\"{}\", self.0); } }\n";
    for (n, e) in [("older", "2021"), ("newer", "2024")] {
        p.write(
            &format!("{n}/Cargo.toml"),
            &format!("[package]\nname = \"{n}\"\nversion = \"0.1.0\"\nedition = \"{e}\"\n"),
        );
        p.write(&format!("{n}/src/lib.rs"), MACRO);
    }
    p.write(
        "Cargo.toml",
        &alone("sample", "[dependencies]\nolder = { path = \"older\" }\nnewer = { path = \"newer\" }\n"),
    );
    p.write(
        "src/main.rs",
        "fn main() { let n = older::block!(); println!(\"{n}\"); let n = newer::block!(); println!(\"{n}\"); }\n",
    );
    let o = p.kaochbuan(&["run", "--quiet"]).output().unwrap();
    assert_eq!(text(&o.stdout), "variable\ntemporary\n9\ntemporary\nvariable\n9\n", "{}", text(&o.stderr));
}
