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

/// The tokens that a procedural macro gives have lost their spaces: rustc puts them back between two tokens, except
/// where it knows that they stick together.
#[test]
fn the_text_of_what_a_macro_gives() {
    let p = Sample::new("text", &[]);
    p.write("Cargo.toml", &alone("sample", "[dependencies]\nagain = { path = \"again\" }\n"));
    p.write("again/Cargo.toml", &package("again", "[lib]\nproc-macro = true\n"));
    p.write(
        "again/src/lib.rs",
        r#"use proc_macro::*;
// Makes the tokens again, as `syn` and `quote` do.
fn again(t: TokenStream) -> TokenStream {
    t.into_iter().map(|t| -> TokenTree { match t {
        TokenTree::Group(g) => Group::new(g.delimiter(), again(g.stream())).into(),
        TokenTree::Punct(p) => Punct::new(p.as_char(), p.spacing()).into(),
        TokenTree::Ident(i) => Ident::new(&i.to_string(), i.span()).into(),
        t => t,
    } }).collect()
}
fn call(name: &str, t: TokenStream) -> TokenStream {
    let mut all: TokenStream = format!("{name}!").parse().unwrap();
    all.extend([TokenTree::from(Group::new(Delimiter::Parenthesis, again(t)))]);
    all
}
#[proc_macro] pub fn show(t: TokenStream) -> TokenStream { call("stringify", t) }
#[proc_macro] pub fn check(t: TokenStream) -> TokenStream { call("assert", t) }
"#,
    );
    p.write(
        "src/main.rs",
        r#"struct S;
impl S { const MAX: u32 = 3; fn id<T>(t: T) -> T { t } }
fn main() {
    println!("{}", again::show!(value <= Self::MAX as usize));
    println!("{}", again::show!(Foo<'db>));
    println!("{}", again::show!(f(&mut a.b)?[1]));
    println!("{}", again::show!(-1 + !a && b || *c));
    println!("{}", again::show!(#[a] fn f(x: &'a u8) -> Vec<Vec<u8>> { x; }));
    println!("{}", again::show!(vec![1..=2]));
    std::panic::set_hook(Box::new(|e| println!("{}", e.payload().downcast_ref::<&str>().unwrap())));
    let v = std::hint::black_box(5);
    let _ = std::panic::catch_unwind(|| again::check!(v <= S::MAX));
    let _ = std::panic::catch_unwind(|| again::check!(S::id::<bool>(v == 1)));
}
"#,
    );
    let o = p.kaochbuan(&["run", "--quiet"]).output().unwrap();
    let want = [
        "value <= Self :: MAX as usize",
        "Foo < 'db >",
        "f(& mut a.b) ? [1]",
        "- 1 + ! a && b || * c",
        "#[a] fn f(x : & 'a u8) -> Vec < Vec < u8 >> { x; }",
        "vec! [1 ..= 2]",
        "assertion failed: v <= S::MAX",
        "assertion failed: S::id::<bool>(v == 1)",
    ];
    assert_eq!(text(&o.stdout).lines().collect::<Vec<_>>(), want, "{}", text(&o.stderr));
}

/// `pub use` of a name that `pub(crate) use m::*` also brings: the first one decides who sees it, even if it is resolved
/// last.
#[test]
fn a_name_imported_twice_is_public() {
    let p = Sample::new("imports", &[]);
    p.write("Cargo.toml", &alone("sample", "[dependencies]\ndep = { path = \"dep\" }\nkeep = { path = \"keep\" }\n"));
    p.write("keep/Cargo.toml", &package("keep", "[lib]\nproc-macro = true\n"));
    p.write("keep/src/lib.rs", "use proc_macro::TokenStream;\n#[proc_macro_derive(Meta)] pub fn meta(_: TokenStream) -> TokenStream { TokenStream::new() }\n#[proc_macro_attribute] pub fn keep(_: TokenStream, t: TokenStream) -> TokenStream { t }\n");
    p.write("dep/Cargo.toml", &package("dep", "[dependencies]\nkeep = { path = \"../keep\" }\n"));
    p.write("dep/src/lib.rs", "pub use rules::one::rules::X;\npub use tell::Tell;\npub mod rules;\nmod tell;\n");
    p.write("dep/src/tell.rs", "pub trait Tell { fn go(&self) -> u8; }\n");
    p.write("dep/src/rules/mod.rs", "pub mod one;\n");
    p.write("dep/src/rules/one/mod.rs", "pub(crate) mod rules;\n");
    p.write(
        "dep/src/rules/one/rules/mod.rs",
        "pub(crate) use bare::*;\npub use errors::X;\npub(crate) use errors::*;\nmod bare;\nmod errors;\n",
    );
    p.write("dep/src/rules/one/rules/bare.rs", "use keep::Meta;\nuse crate::Tell;\n#[derive(Meta)] pub(crate) struct Y;\nimpl Tell for Y { #[keep::keep] fn go(&self) -> u8 { 8 } }\n");
    p.write("dep/src/rules/one/rules/errors.rs", "use keep::{Meta, keep};\nuse crate::Tell;\n#[derive(Meta)] pub struct X { pub n: u8 }\nimpl Tell for X { #[keep] fn go(&self) -> u8 { self.n } }\n#[derive(Meta)] pub(crate) struct Z;\n");
    p.write("src/main.rs", "use dep::{Tell, X};\nfn main() { println!(\"{}\", X { n: 1 }.go()); }\n");
    let o = p.kaochbuan(&["run", "--quiet"]).output().unwrap();
    assert_eq!(text(&o.stdout), "1\n", "{}", text(&o.stderr));
}
