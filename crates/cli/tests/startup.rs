//! Code that runs before `main`: the statics of the section `.init_array`, that `inventory` and `ctor` write for others.
mod common;

use common::{Sample, alone, follow, kaochbuan, package, text};

/// What the crates of this kind do: a list, and a macro that adds an element to it before `main`.
const LIST: &str = r##"
use std::sync::Mutex;
pub static ALL: Mutex<Vec<String>> = Mutex::new(vec![]);
pub fn add(s: &str) { ALL.lock().unwrap().push(s.into()) }
pub fn sorted() -> String { let mut v = ALL.lock().unwrap().clone(); v.sort(); v.join(" ") }
#[macro_export] macro_rules! submit { ($e:expr) => { const _: () = {
    extern "C" fn run() { $crate::add($e) }
    #[used] #[unsafe(link_section = ".init_array")] static RUN: extern "C" fn() = run;
}; } }
#[macro_export] macro_rules! first { ($e:expr) => { const _: () = {
    extern "C" fn run() { $crate::add($e) }
    #[used] #[unsafe(link_section = ".init_array.00100")] static RUN: extern "C" fn() = run;
}; } }
"##;

fn sample(name: &str, main: &str) -> Sample {
    let uses = "[dependencies]\nlist = { path = \"../list\" }\n";
    Sample::new(
        name,
        &[
            (
                "Cargo.toml",
                &alone(
                    "sample",
                    "[dependencies]\nlist = { path = \"list\" }\nbelow = { path = \"below\" }\nnever = { path = \"never\" }\n",
                ),
            ),
            ("list/Cargo.toml", &package("list", "")),
            ("list/src/lib.rs", LIST),
            ("below/Cargo.toml", &package("below", uses)),
            ("below/src/lib.rs", "list::submit!(\"below\");\npub fn here() {}\n"),
            // Nothing names this one: rustc does not link it.
            ("never/Cargo.toml", &package("never", uses)),
            ("never/src/lib.rs", "list::submit!(\"never\");\n"),
            ("src/main.rs", main),
        ],
    )
}

/// Everywhere a macro can place such a static.
#[test]
fn what_runs_before_main() {
    let p = sample(
        "startup",
        r##"
list::submit!("root");
list::first!("priority");
mod inner { list::submit!("module"); pub mod deep { macro_rules! two { ($($e:expr)*) => { $(list::submit!($e);)* } } two!("macro1" "macro2"); } }
extern "C" fn one() { list::add("array1") }
extern "C" fn two() { list::add("array2") }
#[used] #[unsafe(link_section = ".init_array")] static MANY: [extern "C" fn(); 2] = [one, two];
extern "C" fn counts(n: i32, v: *const *const std::ffi::c_char) {
    let last = unsafe { std::ffi::CStr::from_ptr(*v.add(n as usize - 1)) };
    list::add(&format!("args{}{}", n, last.to_str().unwrap()))
}
#[used] #[unsafe(link_section = ".init_array")] static COUNTS: extern "C" fn(i32, *const *const std::ffi::c_char) = counts;
struct S;
impl S { fn method() { list::submit!("method"); } }
trait T { fn given() { list::submit!("trait"); } }
impl T for S {}
fn function() { list::submit!("function"); }
fn main() {
    function(); S::method(); S::given(); below::here();
    println!("{}", list::ALL.lock().unwrap()[0]);
    println!("{}", list::sorted());
}
"##,
    );
    let o = kaochbuan().args(["run", "--quiet"]).arg(&p.dir).args(["--", "word"]).output().unwrap();
    let want = "priority\nargs2word array1 array2 below function macro1 macro2 method module priority root trait\n";
    assert_eq!(text(&o.stdout), want, "{}", text(&o.stderr));
}

#[test]
fn the_end_before_main() {
    let p = sample(
        "startup-exit",
        "const _: () = { extern \"C\" fn run() { println!(\"before\"); std::process::exit(7) } #[used] #[unsafe(link_section = \".init_array\")] static RUN: extern \"C\" fn() = run; };\nfn main() { println!(\"main\") }\n",
    );
    let o = p.kaochbuan(&["run", "--quiet"]).output().unwrap();
    assert_eq!((text(&o.stdout).as_ref(), o.status.code()), ("before\n", Some(7)), "{}", text(&o.stderr));
}

/// The tests see the list. With `--watch`, an element that comes or goes makes them run again, although no function that
/// they use changes.
#[test]
fn tests_see_the_list() {
    let main = |more: &str| {
        format!(
            "{more}\nfn main() {{}}\n#[test] fn list() {{ below::here(); assert_eq!(list::sorted(), \"below one\") }}\n"
        )
    };
    let p = sample("startup-watch", &main("list::submit!(\"one\");"));
    let mut c = kaochbuan();
    c.args(["test", "--watch", "--no-check"]).current_dir(&p.dir);
    let (mut child, lines) = follow(&mut c);
    let until = |end: &str| {
        let mut all = String::new();
        while !all.lines().next_back().is_some_and(|l| l.contains(end)) {
            match lines.recv_timeout(std::time::Duration::from_secs(60)) {
                Ok(l) => all += &format!("{l}\n"),
                Err(e) => panic!("no `{end}`: {e}\n{all}"),
            }
        }
    };
    until(": ok, in");
    p.write("src/main.rs", &main("list::submit!(\"one\"); list::submit!(\"two\");"));
    until(": failed, in");
    p.write("src/main.rs", &main("list::submit!(\"one\");"));
    until(": ok, in");
    child.kill().unwrap();
    child.wait().unwrap();
}
