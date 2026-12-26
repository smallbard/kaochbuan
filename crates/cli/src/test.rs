//! `kaochbuan test`: runs the tests of a package without compiling them.
//!
//! The project is loaded once. Each target then has its own process, created by `fork`, where only its crate is seen with
//! `cfg(test)`: cargo compiles a library twice for the same reason. As rustc does with `--test`, this process adds a
//! `main` that hands the test functions to `libtest`, whose options and output are thus those of `cargo test`.
//!
//! With `--watch`, the process of a target keeps the translated code and follows the sources, but never runs anything
//! itself: each run is a new `fork`, that nothing of the previous ones can disturb.
use std::{
    ffi::CString,
    fmt::Write,
    ops::ControlFlow,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

use anyhow::{Context, bail};
use base_db::{CrateOrigin, SourceDatabase, TargetKind};
use hir::{Crate, DefWithBody, HasSource, ModuleDef};
use hir_def::{DefWithBodyId, FunctionId, TEST_HARNESS as HARNESS};
use hir_expand::attrs::{AstKeyValueMetaExt, expand_cfg_attr};
use ide_db::RootDatabase;
use kaochbuan::{
    Machine, harness,
    project::{Front, load},
};
use syntax::ast::{self, HasAttrs};

use crate::{Options, check};

mod watch;
pub use watch::again;

/// Exit code of `cargo test` when a test fails.
const FAILED: i32 = 101;
const USAGE: &str = "usage: kaochbuan test [--project <folder>] [--lib] [--bin <name>] [--test <name>] [--watch | --no-fail-fast] [--quiet] [--no-check | --full-errors] [<filter>] [-- <options of libtest>]";

struct Asked {
    options: Options,
    /// Kinds and names of the targets; empty: all of them.
    targets: Vec<(&'static str, Option<String>)>,
    fail_fast: bool,
}

fn parse(a: &[String]) -> anyhow::Result<Asked> {
    let mut a = a.iter().cloned();
    let mut asked = Asked { options: Options::new(false), targets: vec![], fail_fast: true };
    let (o, mut filter) = (&mut asked.options, None);
    while let Some(x) = a.next() {
        match x.as_str() {
            "--" => {
                o.args = a.collect();
                break;
            }
            "--project" => o.project = a.next().context(USAGE)?.into(),
            "--lib" => asked.targets.push(("lib", None)),
            "--bin" => asked.targets.push(("bin", Some(a.next().context(USAGE)?))),
            "--test" => asked.targets.push(("test", Some(a.next().context(USAGE)?))),
            "--no-fail-fast" => asked.fail_fast = false,
            "--watch" => o.watch = true,
            "--no-check" => o.check = false,
            "--full-errors" => o.full_errors = true,
            "--quiet" => o.quiet = true,
            x if x.starts_with('-') => bail!("unknown option: {x}\n{USAGE}"),
            x if filter.is_none() => filter = Some(x.to_owned()),
            _ => bail!("a single filter is accepted\n{USAGE}"),
        }
    }
    o.args.splice(0..0, filter);
    o.tests = true;
    o.project = std::fs::canonicalize(&o.project).with_context(|| o.project.display().to_string())?;
    Ok(asked)
}

/// A target that `cargo test` would run.
struct Target {
    kind: &'static str,
    name: String,
    /// Folder of its package, where its tests run.
    dir: PathBuf,
    root: PathBuf,
    features: Vec<String>,
    /// Its documentation can contain tests.
    documented: bool,
    /// `harness = false`, which cargo does not tell.
    own_harness: bool,
}
impl Target {
    /// What `cargo test` would write.
    fn title(&self) -> String {
        let root = self.root.strip_prefix(&self.dir).unwrap_or(&self.root).display();
        if self.kind == "test" { root.to_string() } else { format!("unit tests of {root}") }
    }
    fn matches(&self, k: TargetKind) -> bool {
        match k {
            TargetKind::Bin => self.kind == "bin",
            TargetKind::Lib { .. } => self.kind == "lib",
            TargetKind::Test => self.kind == "test",
            _ => false,
        }
    }
}
/// Targets of the package of this folder, or of all those of the workspace if it only contains others.
fn targets(project: &Path) -> anyhow::Result<Vec<Target>> {
    let out = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .current_dir(project)
        .output()
        .context("cargo metadata")?;
    if !out.status.success() {
        bail!("cargo metadata: {}", String::from_utf8_lossy(&out.stderr).trim());
    }
    let m: serde_json::Value = serde_json::from_slice(&out.stdout)?;
    let list = |v: &serde_json::Value| v.as_array().cloned().unwrap_or_default();
    let text = |v: &serde_json::Value| v.as_str().unwrap_or_default().to_owned();
    let dir = |p: &serde_json::Value| Path::new(&text(&p["manifest_path"])).parent().map(Path::to_owned);
    let mut packages = list(&m["packages"]);
    if packages.iter().any(|p| dir(p).is_some_and(|d| d == project)) {
        packages.retain(|p| dir(p).is_some_and(|d| d == project));
    } else {
        let default = list(&m["workspace_default_members"]);
        packages.retain(|p| default.contains(&p["id"]));
    }
    let mut all = vec![];
    for p in &packages {
        let manifest = std::fs::read_to_string(text(&p["manifest_path"])).unwrap_or_default();
        for t in list(&p["targets"]) {
            let kinds: Vec<String> = list(&t["kind"]).iter().map(text).collect();
            let kind = match kinds.first().map_or("", |k| k) {
                "bin" => "bin",
                "test" => "test",
                "example" | "bench" | "custom-build" => continue,
                _ => "lib",
            };
            if t["test"] == true {
                all.push(Target {
                    kind,
                    name: text(&t["name"]),
                    dir: dir(p).context("folder of a package")?,
                    root: text(&t["src_path"]).into(),
                    features: list(&t["required-features"]).iter().map(text).collect(),
                    documented: t["doctest"] == true,
                    own_harness: without_harness(&manifest, kind, &text(&t["name"])),
                });
            }
        }
    }
    // The order of cargo.
    all.sort_by_key(|t| (t.dir.clone(), ["lib", "bin", "test"].iter().position(|k| *k == t.kind), t.name.clone()));
    Ok(all)
}

/// Does the section of this target, in `Cargo.toml`, contain `harness = false`?
fn without_harness(manifest: &str, kind: &str, name: &str) -> bool {
    let section = if kind == "lib" { "[lib]".to_owned() } else { format!("[[{kind}]]") };
    let plain = |l: &str| l.split('#').next().unwrap_or_default().replace([' ', '\t'], "").replace('\'', "\"");
    let lines: Vec<String> = manifest.lines().map(plain).collect();
    lines
        .split(|l| l.starts_with('['))
        .zip(std::iter::once("").chain(lines.iter().filter(|l| l.starts_with('[')).map(String::as_str)))
        .any(|(body, head)| {
            head == section
                && body.iter().any(|l| l == "harness=false")
                && (kind == "lib" || body.contains(&format!("name=\"{name}\"")))
        })
}

/// Text of the files of the crate, its modules only.
fn mentions(db: &RootDatabase, k: Crate, what: impl Fn(&str) -> bool) -> bool {
    k.modules(db).iter().any(|m| m.as_source_file_id(db).is_some_and(|f| what(db.file_text(f.file_id(db)).text(db))))
}
fn has_doc_tests(text: &str) -> bool {
    text.lines().any(|l| {
        let l = l.trim_start();
        (l.starts_with("///") || l.starts_with("//!")) && l.contains("```")
    })
}

/// Call of the harness for each test, in the order of their names: `libtest` relies on it.
fn collect(db: &RootDatabase, k: Crate) -> Vec<String> {
    let edition = k.edition(db);
    let mut all = vec![];
    for m in k.modules(db) {
        // From the root, which has no name.
        let path: Vec<String> = m
            .path_to_root(db)
            .iter()
            .rev()
            .filter_map(|m| Some(m.name(db)?.display(db, edition).to_string()))
            .collect();
        for d in m.declarations(db) {
            let ModuleDef::Function(f) = d else { continue };
            if !f.is_test(db) {
                continue;
            }
            let name = path.iter().cloned().chain([f.name(db).display(db, edition).to_string()]).collect::<Vec<_>>();
            let name = name.join("::");
            let (mut ignore, mut panic) = (("false", None), "No".to_owned());
            let attrs = f.source(db).into_iter().flat_map(|s| s.value.attrs().collect::<Vec<_>>());
            let _: Option<()> = expand_cfg_attr(
                attrs,
                || k.cfg(db),
                |meta, _| {
                    // `ignore`, `ignore = "why"`, `should_panic(expected = "text")`...
                    let text = |t: Option<String>| t.map(|t| format!("{t:?}"));
                    match &meta {
                        ast::Meta::PathMeta(m) => match &*name_of(m.path()) {
                            "ignore" => ignore = ("true", None),
                            "should_panic" => panic = "Yes".into(),
                            _ => {}
                        },
                        ast::Meta::KeyValueMeta(m) => match &*name_of(m.path()) {
                            "ignore" => ignore = ("true", text(m.value_string().map(|t| t.to_string()))),
                            "should_panic" => {
                                if let Some(t) = text(m.value_string().map(|t| t.to_string())) {
                                    panic = format!("YesWithMessage({t})");
                                }
                            }
                            _ => {}
                        },
                        ast::Meta::TokenTreeMeta(m) if name_of(m.path()) == "should_panic" => {
                            let tokens = m.token_tree().map_or_default(|t| t.to_string());
                            // `(expected = "text")`: the literal is kept as it is written.
                            let text = tokens
                                .trim_start_matches('(')
                                .trim_end_matches(')')
                                .split_once('=')
                                .map(|(_, t)| t.trim().trim_end_matches(',').trim().to_owned());
                            panic = text.map_or("Yes".into(), |t| format!("YesWithMessage({t})"));
                        }
                        _ => {}
                    }
                    ControlFlow::Continue(())
                },
            );
            let why = ignore.1.map_or("None".into(), |t| format!("Some({t})"));
            all.push((
                name.clone(),
                format!("&one({name:?}, {}, {why}, test::ShouldPanic::{panic}, || test::assert_test_result(crate::{name}()))", ignore.0),
            ));
        }
    }
    all.sort();
    all.into_iter().map(|t| t.1).collect()
}
fn name_of(p: Option<ast::Path>) -> String {
    p.map_or_default(|p| p.to_string())
}
/// The `main` of rustc's own harness. Nothing comes from the prelude: the crate can do without it.
fn harness(tests: &[String]) -> String {
    let mut s = format!(
        "mod {HARNESS} {{
    extern crate std;
    extern crate test;
    use self::std::{{option::Option::{{self, None, Some}}, process::ExitCode, result::Result, string::String}};
    fn one(name: &'static str, ignore: bool, ignore_message: Option<&'static str>, should_panic: test::ShouldPanic, f: fn() -> Result<(), String>) -> test::TestDescAndFn {{
        test::TestDescAndFn {{
            desc: test::TestDesc {{ name: test::StaticTestName(name), ignore, ignore_message, source_file: \"\", start_line: 0, start_col: 0, end_line: 0, end_col: 0, should_panic, compile_fail: false, no_run: false, test_type: test::TestType::Unknown }},
            testfn: test::StaticTestFn(f),
        }}
    }}
    pub fn main() -> ExitCode {{
        test::test_main_env_args(&[
"
    );
    for t in tests {
        let _ = writeln!(s, "{t},");
    }
    s + "        ])\n    }\n}\n"
}

/// `main` declared by this module.
fn main_in(db: &RootDatabase, m: hir::Module) -> Option<FunctionId> {
    m.declarations(db).into_iter().find_map(|d| match d {
        ModuleDef::Function(f) if f.name(db).as_str() == "main" => {
            match DefWithBodyId::try_from(DefWithBody::from(f)) {
                Ok(DefWithBodyId::FunctionId(id)) => Some(id),
                _ => None,
            }
        }
        _ => None,
    })
}

/// In the process of this target: runs its tests, and gives the exit code.
fn run(o: &Options, mut db: RootDatabase, k: Crate, t: &Target) -> anyhow::Result<i32> {
    settle_in(&db, k, t)?;
    harness::enable(&mut db, k.into());
    let tests = hir::attach_db(&db, || collect(&db, k));
    if !tests.is_empty() {
        harness::append(&mut db, k.into(), &harness(&tests));
    }
    let shared: &'static RootDatabase = Box::leak(Box::new(db));
    let main = hir::attach_db(shared, || entry(shared, k, t, !tests.is_empty()));
    let Some(main) = main else {
        if !tests.is_empty() {
            bail!("the tests cannot be found again");
        }
        if !o.quiet {
            eprintln!("[kaochbuan] no test");
        }
        return Ok(0);
    };
    let args = crate::argv(t.name.clone(), o)?;
    // A test that cannot be translated fails like the others.
    let vm: &'static Machine<'static> = Box::leak(Machine::new(shared, k.into()).with_libs(&o.project).live());
    execute(vm, main, &args)
}
fn execute(vm: &Machine<'static>, main: FunctionId, args: &[CString]) -> anyhow::Result<i32> {
    let before = kaochbuan::traps().len();
    let code = vm.main(main, args).map_err(|e| anyhow::anyhow!("{e:?}"))?;
    // It panics: enough for a `should_panic` test to pass.
    let traps = kaochbuan::traps().split_off(before);
    for t in &traps {
        eprintln!("[kaochbuan] code that cannot run: {t}");
    }
    Ok(if code == 0 && !traps.is_empty() { FAILED } else { code })
}
/// The `main` to run, with or without the harness.
fn entry(db: &RootDatabase, k: Crate, t: &Target, harness: bool) -> Option<FunctionId> {
    let root = k.root_module(db);
    if !harness {
        // A target with `harness = false` runs its own `main`.
        return (t.kind == "test").then(|| main_in(db, root)).flatten();
    }
    root.children(db).find(|m| m.name(db).is_some_and(|n| n.as_str() == HARNESS)).and_then(|m| main_in(db, m))
}
/// Runs in the folder and with the variables of the package, as with cargo.
fn settle_in(db: &RootDatabase, k: Crate, t: &Target) -> anyhow::Result<()> {
    std::env::set_current_dir(&t.dir).with_context(|| t.dir.display().to_string())?;
    let env: Vec<(String, String)> = base_db::Crate::from(k).env(db).clone().into();
    // No other thread is running yet.
    for (k, v) in env.iter().filter(|(k, _)| k.starts_with("CARGO_") || k == "OUT_DIR") {
        unsafe { std::env::set_var(k, v) }
    }
    Ok(())
}
/// The same, in a process of its own: a test can change everything that belongs to it.
fn apart(o: &Options, db: RootDatabase, k: Crate, t: &Target) -> anyhow::Result<(RootDatabase, i32)> {
    match unsafe { libc::fork() } {
        0 => {
            unsafe {
                libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
            }
            let code = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(o, db, k, t)));
            std::process::exit(match code {
                Ok(Ok(c)) => c,
                Ok(Err(e)) => {
                    eprintln!("Error: {e:?}");
                    FAILED
                }
                Err(_) => FAILED,
            })
        }
        -1 => Err(std::io::Error::last_os_error().into()),
        pid => {
            let mut st = 0;
            while unsafe { libc::waitpid(pid, &mut st, 0) } < 0 {}
            if libc::WIFSIGNALED(st) {
                eprintln!("[kaochbuan] stopped by signal {}", libc::WTERMSIG(st));
                return Ok((db, FAILED));
            }
            Ok((db, libc::WEXITSTATUS(st)))
        }
    }
}

/// The targets to run with their crate, and what is left out, with the reason.
fn sort_out(front: &Front, all: Vec<Target>, whole: bool) -> (Vec<(Target, Crate)>, Vec<String>) {
    let db = &front.db;
    let (mut kept, mut skipped) = (vec![], vec![]);
    for t in all {
        let root = kaochbuan::project::logical(&t.root);
        let found = hir::attach_db(db, || {
            Crate::all(db).into_iter().find(|k| {
                let data = base_db::Crate::from(*k).data(db);
                let path = front.vfs.file_path(data.root_file_id);
                t.matches(data.target_kind) && path.as_path().is_some_and(|p| AsRef::<Path>::as_ref(p) == root)
            })
        });
        let Some(k) = found else {
            skipped.push(format!("{}: not found by rust-analyzer", t.title()));
            continue;
        };
        if let Some(f) = t.features.iter().find(|f| !harness::has_feature(db, k.into(), f)) {
            skipped.push(format!("{}: needs the feature `{f}`", t.title()));
            continue;
        }
        if t.kind == "test" && mentions(db, k, |t| t.contains("CARGO_BIN_EXE_")) {
            skipped.push(format!("{}: needs a compiled binary of the package", t.title()));
            continue;
        }
        // `test`, in this crate, must be the one of the standard library.
        let own =
            |d: &hir::CrateDependency| d.name.as_str() == "test" && !matches!(d.krate.origin(db), CrateOrigin::Lang(_));
        // The `main` of an integration test is easy to find; elsewhere, it often comes from another crate.
        if k.dependencies(db).iter().any(own) || t.own_harness && t.kind != "test" {
            skipped.push(format!("{}: has its own test harness", t.title()));
            continue;
        }
        if t.documented && whole && mentions(db, k, has_doc_tests) {
            skipped.push(format!("documentation of {}: use `cargo test --doc`", t.name));
        }
        kept.push((t, k));
    }
    (kept, skipped)
}

pub fn main(args: &[String]) -> anyhow::Result<i32> {
    let Asked { options: o, targets: only, fail_fast } = parse(args)?;
    let t = Instant::now();
    let mut all = targets(&o.project)?;
    if !only.is_empty() {
        for (kind, name) in &only {
            if !all.iter().any(|t| t.kind == *kind && name.as_ref().is_none_or(|n| *n == t.name)) {
                bail!(
                    "no target with tests for `--{kind}{}`",
                    name.as_ref().map_or(String::new(), |n| format!(" {n}"))
                );
            }
        }
        all.retain(|t| only.iter().any(|(k, n)| t.kind == *k && n.as_ref().is_none_or(|n| *n == t.name)));
    }
    let mut front = load(&o.project)?;
    kaochbuan::names::resolve(&front.db, None);
    if !o.quiet {
        eprintln!("[kaochbuan] project loaded in {:.1?}", t.elapsed());
    }
    check::start(&o);
    let (all, mut skipped) = sort_out(&front, all, only.is_empty());
    if o.watch {
        for s in &skipped {
            eprintln!("[kaochbuan] not run: {s}");
        }
        return watch::all(&o, front, all);
    }
    let mut failed = vec![];
    for (i, (t, k)) in all.iter().enumerate() {
        if !o.quiet {
            eprintln!("[kaochbuan] {}", t.title());
        }
        let code;
        (front.db, code) = apart(&o, front.db, *k, t)?;
        if code != 0 {
            failed.push(t.title());
            if fail_fast {
                skipped.extend(
                    all[i + 1..].iter().map(|t| format!("{}: after a failure (see `--no-fail-fast`)", t.0.title())),
                );
                break;
            }
        }
    }
    for s in &skipped {
        eprintln!("[kaochbuan] not run: {s}");
    }
    for f in &failed {
        eprintln!("[kaochbuan] failed: {f}");
    }
    // Tests that pass prove nothing if rustc rejects the code.
    let rejected = check::verdict() == Some(false);
    Ok(if failed.is_empty() && !rejected { 0 } else { FAILED })
}
