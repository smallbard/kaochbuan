//! `kaochbuan test`: runs the tests of a package without compiling them.
//!
//! The project is loaded once. Each target then has its own process, created by `fork`, where only its crate is seen with
//! `cfg(test)`: cargo compiles a library twice for the same reason. As rustc does with `--test`, this process adds a
//! `main` that hands the test functions to `libtest`, whose options and output are thus those of `cargo test`.
//!
//! With `--watch`, the process of a target keeps the translated code and follows the sources, but never runs anything
//! itself: each run is a new `fork`, that nothing of the previous ones can disturb.
use std::{
    collections::{BTreeMap, HashSet, VecDeque},
    ffi::{CString, OsString},
    fmt::Write as _,
    io::{Read, Write},
    ops::ControlFlow,
    os::{
        fd::{AsFd, AsRawFd, OwnedFd},
        unix::net::UnixStream,
    },
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

use anyhow::{Context, bail};
use base_db::{CrateOrigin, LangCrateOrigin, SourceDatabase, TargetKind};
use hir::{Crate, DefWithBody, HasSource, ModuleDef};
use hir_def::{DefWithBodyId, FunctionId, TEST_HARNESS as HARNESS};
use hir_expand::attrs::{AstKeyValueMetaExt, expand_cfg_attr};
use ide_db::RootDatabase;
use kaochbuan::{
    Machine,
    depend::Delta,
    find, harness,
    project::{Front, cache, digest, load},
};
use syntax::ast::{self, HasAttrs};

use crate::{Options, check, memory};

mod watch;
pub use watch::again;

/// Exit code of `cargo test` when a test fails.
const FAILED: i32 = 101;
/// Translation made ahead between two looks at the turn.
const STEP: Duration = Duration::from_millis(20);
const USAGE: &str = "usage: kaochbuan test [--project <folder>] [--workspace [--exclude <package>] | -p <package>] [--lib] [--bin <name>] [--test <name>] [--watch | --no-fail-fast] [--service] [--quiet] [--no-check | --full-errors] [<filter>] [-- <options of libtest>]";

/// The packages to test, with the rules of cargo.
enum Packages {
    /// That of the folder, or the default ones of the workspace at its root.
    Here,
    Named(Vec<String>),
    /// All but these ones.
    AllBut(Vec<String>),
}
impl Packages {
    /// The same choice, for `cargo check`.
    fn args(&self) -> Vec<String> {
        let each = |o: &str, l: &[String]| l.iter().flat_map(|p| [o.to_owned(), p.clone()]).collect();
        match self {
            Packages::Here => vec![],
            Packages::Named(l) => each("--package", l),
            Packages::AllBut(l) => [vec!["--workspace".to_owned()], each("--exclude", l)].concat(),
        }
    }
}

struct Asked {
    options: Options,
    /// Kinds and names of the targets; empty: all of them.
    targets: Vec<(&'static str, Option<String>)>,
    packages: Packages,
    fail_fast: bool,
}

/// `cwd`: the folder that the paths start from.
fn parse(a: &[String], cwd: &Path) -> anyhow::Result<Asked> {
    let mut a = a.iter().cloned();
    let mut asked = Asked { options: Options::new(false), targets: vec![], packages: Packages::Here, fail_fast: true };
    let (o, mut filter) = (&mut asked.options, None);
    o.service = std::env::var_os("KAO_SERVICE").is_some_and(|v| v == "1");
    let (mut workspace, mut named, mut excluded) = (false, vec![], vec![]);
    while let Some(x) = a.next() {
        match x.as_str() {
            "--" => {
                o.args = a.collect();
                break;
            }
            "--project" => o.project = a.next().context(USAGE)?.into(),
            "--workspace" | "--all" => workspace = true,
            "-p" | "--package" => named.push(a.next().context(USAGE)?),
            "--exclude" => excluded.push(a.next().context(USAGE)?),
            "--lib" => asked.targets.push(("lib", None)),
            "--bin" => asked.targets.push(("bin", Some(a.next().context(USAGE)?))),
            "--test" => asked.targets.push(("test", Some(a.next().context(USAGE)?))),
            "--no-fail-fast" => asked.fail_fast = false,
            "--watch" => o.watch = true,
            "--service" => o.service = true,
            "--no-check" => o.check = false,
            "--full-errors" => o.full_errors = true,
            "--quiet" => o.quiet = true,
            x if x.starts_with('-') => bail!("unknown option: {x}\n{USAGE}"),
            x if filter.is_none() => filter = Some(x.to_owned()),
            _ => bail!("a single filter is accepted\n{USAGE}"),
        }
    }
    o.args.splice(0..0, filter);
    asked.packages = match (workspace, named.is_empty()) {
        // As for cargo, `--workspace` wins.
        (true, _) => Packages::AllBut(excluded),
        _ if !excluded.is_empty() => bail!("`--exclude` only goes with `--workspace`\n{USAGE}"),
        (_, false) => Packages::Named(named),
        _ => Packages::Here,
    };
    o.checked = [vec!["--tests".to_owned()], asked.packages.args()].concat();
    o.project = std::fs::canonicalize(cwd.join(&o.project)).with_context(|| o.project.display().to_string())?;
    Ok(asked)
}

/// A target that `cargo test` would run.
#[derive(Clone)]
struct Target {
    package: String,
    /// Several packages have tests: the titles say which one.
    several: bool,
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
        let title = if self.kind == "test" { root.to_string() } else { format!("unit tests of {root}") };
        if self.several { format!("{}: {title}", self.package) } else { title }
    }
    fn find(&self, front: &Front) -> Option<Crate> {
        let db = &front.db;
        let root = kaochbuan::project::logical(&self.root);
        hir::attach_db(db, || {
            Crate::all(db).into_iter().find(|k| {
                let data = base_db::Crate::from(*k).data(db);
                let path = front.vfs.file_path(data.root_file_id);
                self.matches(data.target_kind) && path.as_path().is_some_and(|p| AsRef::<Path>::as_ref(p) == root)
            })
        })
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
/// Environment of a command.
pub type Env = [(OsString, OsString)];
/// Targets of these packages.
fn targets(project: &Path, asked: &Packages, env: &Env) -> anyhow::Result<Vec<Target>> {
    let out = Command::new("cargo")
        .env_clear()
        .envs(env.iter().map(|(k, v)| (k, v)))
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
    let known = |n: &String| packages.iter().any(|p| p["name"] == n.as_str());
    match asked {
        Packages::Here => {
            // The closest package above; at the root of the workspace, its manifest chooses.
            let root = PathBuf::from(text(&m["workspace_root"]));
            let near = packages.iter().filter_map(dir).filter(|d| project.starts_with(d) && *d != root);
            match near.max_by_key(|d| d.components().count()) {
                Some(near) => packages.retain(|p| dir(p).is_some_and(|d| d == near)),
                None => {
                    let default = list(&m["workspace_default_members"]);
                    packages.retain(|p| default.contains(&p["id"]));
                }
            }
        }
        Packages::Named(l) => {
            if let Some(n) = l.iter().find(|n| !known(n)) {
                bail!("no package `{n}` in the workspace");
            }
            packages.retain(|p| l.iter().any(|n| p["name"] == n.as_str()));
        }
        Packages::AllBut(l) => {
            for n in l.iter().filter(|n| !known(n)) {
                eprintln!("[kaochbuan] no package `{n}` to exclude in the workspace");
            }
            packages.retain(|p| !l.iter().any(|n| p["name"] == n.as_str()));
        }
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
                    package: text(&p["name"]),
                    several: packages.len() > 1,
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
    all.sort_by_key(|t| (t.package.clone(), ["lib", "bin", "test"].iter().position(|k| *k == t.kind), t.name.clone()));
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

/// The tests for the harness: none if the target has its own, which ignores `#[test]`.
fn for_harness(db: &RootDatabase, k: Crate, t: &Target) -> Vec<String> {
    if t.own_harness { vec![] } else { collect(db, k) }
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

/// Functions that a run used, and those that became machine code. Nothing else of its work remains: with this, another
/// process can do it again ahead of time.
#[derive(Default)]
struct Needs {
    used: HashSet<u64>,
    hot: HashSet<u64>,
}
impl Needs {
    /// Those of all these profiles.
    fn all(profiles: impl Iterator<Item = impl AsRef<Path>>) -> Needs {
        let mut all = Needs::default();
        for n in profiles.filter_map(|p| Needs::read(&std::fs::read(p).ok()?)) {
            all.used.extend(n.used);
            all.hot.extend(n.hot);
        }
        all
    }
    fn of(vm: &Machine<'static>) -> Needs {
        Needs { used: vm.used().into_iter().collect(), hot: vm.hot().into_iter().collect() }
    }
    fn bytes(&self) -> Vec<u8> {
        let n = [self.used.len() as u64];
        n.iter().chain(&self.used).chain(&self.hot).flat_map(|n| n.to_ne_bytes()).collect()
    }
    fn read(b: &[u8]) -> Option<Needs> {
        let all: Vec<u64> = b.as_chunks().0.iter().map(|b| u64::from_ne_bytes(*b)).collect();
        let (n, all) = all.split_first()?;
        let (used, hot) = all.split_at_checked(*n as usize)?;
        Some(Needs { used: used.iter().copied().collect(), hot: hot.iter().copied().collect() })
    }
    /// Notes them with those of the previous runs: a filter can have left out some tests.
    fn add(&self, old: Option<Needs>, path: &Path) -> std::io::Result<()> {
        let mut all = old.filter(|o| o.used.len() < crate::base::PROFILE_MAX).unwrap_or_default();
        let had = (all.used.len(), all.hot.len());
        all.used.extend(&self.used);
        all.hot.extend(&self.hot);
        if had == (all.used.len(), all.hot.len()) {
            return Ok(());
        }
        let new = path.with_extension(std::process::id().to_string());
        path.parent().map_or(Ok(()), std::fs::create_dir_all)?;
        std::fs::write(&new, all.bytes())?;
        std::fs::rename(&new, path)
    }
    /// Translates and compiles for a moment. True when nothing remains.
    fn meet(&self, vm: &Machine<'static>, main: FunctionId, tried: &mut HashSet<usize>, step: Duration) -> bool {
        vm.prepare(main, step, Some(&self.used), tried)
            && vm.heat(&self.hot, step)
            // The compilation can reach functions that the first pass did not see.
            && vm.prepare(main, step, Some(&self.used), tried)
    }
}
/// Where the runs of this target note what they need, for the next ones.
fn profile(t: &Target) -> PathBuf {
    let of = crate::service::key(&t.dir).join(t.kind).join(&t.name);
    cache().join("profiles").join(format!("test-{:016x}", digest(of.as_os_str().as_encoded_bytes())))
}

/// Where `libtest` starts, and its crate.
pub fn start(db: &RootDatabase) -> anyhow::Result<(FunctionId, Crate)> {
    hir::attach_db(db, || {
        let k = find::lang_crate(db, LangCrateOrigin::Test)?;
        Some((find::function(db, LangCrateOrigin::Test, &["test_main_env_args"])?, k.into()))
    })
    .context("`test` not found in the standard library")
}
/// What a base prepares for a target: what the previous runs of its tests used.
struct One {
    target: Target,
    tried: HashSet<usize>,
    done: bool,
}
/// The targets that have been asked for, by their profile.
#[derive(Default)]
pub struct Ahead(BTreeMap<PathBuf, One>);
impl Ahead {
    /// Adds the targets of this request, as the base whose repository is in `top` sees them. True if there are new ones.
    pub fn want(&mut self, r: &Request, top: &Path) -> bool {
        let from = crate::service::tree(&r.asked.options.project).0;
        let had = self.0.len();
        for t in &r.targets {
            self.0.entry(profile(t)).or_insert_with(|| {
                let mut target = t.clone();
                target.root = kaochbuan::project::moved(&t.root, &from, top).unwrap_or(target.root);
                One { target, tried: HashSet::new(), done: false }
            });
        }
        self.0.len() != had
    }
    pub fn again(&mut self) {
        self.0.values_mut().for_each(|o| (o.tried, o.done) = Default::default());
    }
    /// Something can be prepared: a run has told what it used.
    pub fn can(&self) -> bool {
        self.0.iter().any(|(p, o)| !o.done && p.exists())
    }
    pub fn waits(&self) -> bool {
        self.0.values().any(|o| !o.done)
    }
    /// Prepares for a moment. `vm` then sees the project from another crate.
    pub fn prepare(&mut self, front: &Front, vm: &mut Machine<'static>, start: FunctionId, budget: Duration) {
        let _quiet = Quiet::new();
        let end = Instant::now() + budget;
        for (p, o) in self.0.iter_mut().filter(|(p, o)| !o.done && p.exists()) {
            let Some(k) = o.target.find(front) else {
                o.done = true;
                continue;
            };
            let needs = Needs::all([p].into_iter());
            vm.look_from(k.into());
            if o.tried.is_empty() {
                vm.seed(k.into(), &needs.used);
                // This looks at all the functions of the workspace, which remains to be known.
                vm.before_main(k.into());
            }
            while !o.done && Instant::now() < end {
                o.done = needs.meet(vm, start, &mut o.tried, STEP);
            }
            if !o.done {
                return;
            }
        }
    }
}

/// The loaded project, and a machine that has already translated what all the tests use: `libtest` and the start of a
/// program. The process of each target inherits both, and changes them for its crate.
#[derive(Clone, Copy)]
struct Loaded {
    front: *mut Front,
    vm: *mut Machine<'static>,
}
impl Loaded {
    fn new(front: Front) -> anyhow::Result<Loaded> {
        let front = Box::into_raw(Box::new(front));
        let db: &'static RootDatabase = unsafe { &(*front).db };
        let vm = Box::into_raw(Machine::new(db, start(db)?.1.into()).live());
        Ok(Loaded { front, vm })
    }
    fn prepare(&self, all: &[(Target, Crate)]) -> anyhow::Result<()> {
        let Loaded { front, vm } = *self;
        let (vm_, mut tried) = (unsafe { &*vm }, HashSet::new());
        let start = start(unsafe { &(*front).db })?.0;
        let needs = Needs::all(all.iter().map(|(t, _)| profile(t)));
        let quiet = Quiet::new();
        if needs.used.is_empty() {
            while !vm_.prepare(start, STEP, None, &mut tried) {}
        } else {
            while !needs.meet(vm_, start, &mut tried, STEP) {}
        }
        drop(quiet);
        // The analysis that is no longer needed goes away here, instead of in each process. The second pass takes what the
        // first one made useless.
        for _ in 0..2 {
            unsafe {
                vm_.tidy(&raw mut (*front).db);
            }
        }
        kaochbuan::settle();
        Ok(())
    }
    /// In the process of this target: the whole becomes the test program of its crate. Returns its root file, with its text
    /// before the addition of the harness.
    ///
    /// # Safety
    /// Nothing else must refer to the database or to the machine.
    unsafe fn become_tests(
        self,
        o: &Options,
        k: Crate,
        text: impl FnOnce(&RootDatabase) -> String,
    ) -> (vfs::FileId, String) {
        let front = unsafe { &mut *self.front };
        let krate = base_db::Crate::from(k);
        let before = krate.cfg_options(&front.db).clone();
        harness::enable(&mut front.db, krate);
        // Only a session has notes on its code: without them, the whole crate is translated again.
        let after = krate.cfg_options(&front.db).clone();
        let delta = Delta { tests: Some((krate, before, after)), ..Delta::default() };
        let text = hir::attach_db(&front.db, || text(&front.db));
        let root = harness::append(&mut front.db, k.into(), &text);
        let (sources, kept) = (front.sources(), front.without(&[k.into()].into()));
        hir::attach_db(&front.db, || unsafe {
            (*self.vm).switch(&o.project, k.into(), &sources, &kept, &delta);
            if memory::separated() && std::env::var_os("KAO_CHECK").is_some_and(|v| v == "1") {
                crate::base::check(&*self.vm);
            }
            (*self.vm).unfollow();
        });
        root
    }
}

/// In the process of this target: runs its tests when its turn comes, and gives the exit code. Until then, it translates
/// what they can reach: nothing of the program runs.
fn run(o: &Options, loaded: Loaded, k: Crate, t: &Target, turn: &mut Turn) -> anyhow::Result<i32> {
    settle_in(unsafe { &(*loaded.front).db }, k, t)?;
    let mut any = false;
    unsafe {
        loaded.become_tests(o, k, |db| {
            let tests = for_harness(db, k, t);
            any = !tests.is_empty();
            if any { harness(&tests) } else { String::new() }
        });
    }
    let (db, vm): (&'static RootDatabase, &'static Machine<'static>) = unsafe { (&(*loaded.front).db, &*loaded.vm) };
    let Some(main) = hir::attach_db(db, || entry(db, k, t, any)) else {
        if any {
            bail!("the tests cannot be found again");
        }
        turn.wait();
        if !o.quiet {
            eprintln!("[kaochbuan] no test");
        }
        return Ok(0);
    };
    let args = crate::argv(t.name.clone(), o)?;
    let (path, mut tried) = (profile(t), HashSet::new());
    let known = std::fs::read(&path).ok().and_then(|b| Needs::read(&b));
    // Without a profile, everything that the tests can reach: too much to compile it as well.
    let mut ready = || match &known {
        Some(n) => n.meet(vm, main, &mut tried, STEP),
        None => vm.prepare(main, STEP, None, &mut tried),
    };
    // A constant can panic there without any test using it; if one does, it will panic again.
    let quiet = Quiet::new();
    while !turn.came() && !ready() {}
    drop(quiet);
    turn.wait();
    let before = vm.work();
    let code = fresh(vm, main, args);
    if vm.work() != before || known.is_none() {
        // On failure, the next run will only be slower.
        let _ = Needs::of(vm).add(known, &path);
    }
    Ok(code)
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
/// Nothing reaches the standard error.
struct Quiet(Option<OwnedFd>);
impl Quiet {
    fn new() -> Quiet {
        let kept = std::io::stderr().as_fd().try_clone_to_owned().ok();
        if let (Some(_), Ok(null)) = (&kept, std::fs::File::create("/dev/null")) {
            unsafe {
                libc::dup2(null.as_raw_fd(), 2);
            }
        }
        Quiet(kept)
    }
}
impl Drop for Quiet {
    fn drop(&mut self) {
        if let Some(f) = &self.0 {
            unsafe {
                libc::dup2(f.as_raw_fd(), 2);
            }
        }
    }
}
/// The same, on a new thread: a constant that panicked while it was prepared leaves this one panicking.
fn fresh(vm: &'static Machine<'static>, main: FunctionId, args: Vec<CString>) -> i32 {
    vm.program.be_strict();
    struct Vm(&'static Machine<'static>);
    unsafe impl Send for Vm {}
    let vm = Vm(vm);
    let r = kaochbuan::deep_thread("main").spawn(move || {
        let vm = vm;
        execute(vm.0, main, &args).unwrap_or_else(|e| {
            eprintln!("Error: {e:?}");
            FAILED
        })
    });
    r.ok().and_then(|t| t.join().ok()).unwrap_or(FAILED)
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
        unsafe { std::env::set_var(k, kaochbuan::project::real(v.as_ref())) }
    }
    Ok(())
}
/// Tells a process that it can run its tests: those of two targets never run at the same time, as with cargo.
struct Turn(UnixStream, bool);
impl Turn {
    fn came(&mut self) -> bool {
        let mut p = libc::pollfd { fd: self.0.as_raw_fd(), events: libc::POLLIN, revents: 0 };
        self.1 || unsafe { libc::poll(&mut p, 1, 0) } > 0
    }
    fn wait(&mut self) {
        if !std::mem::replace(&mut self.1, true) {
            let _ = self.0.read_exact(&mut [0]);
        }
    }
}
/// Process of a target: a test can change everything that belongs to it.
struct Apart {
    pid: libc::pid_t,
    turn: UnixStream,
}
impl Apart {
    /// Its exit code, once its tests have run.
    fn run(mut self) -> i32 {
        let _ = self.turn.write_all(&[1]);
        let mut st = 0;
        while unsafe { libc::waitpid(self.pid, &mut st, 0) } < 0 {}
        if libc::WIFSIGNALED(st) {
            eprintln!("[kaochbuan] stopped by signal {}", libc::WTERMSIG(st));
            return FAILED;
        }
        libc::WEXITSTATUS(st)
    }
    fn stop(self) {
        unsafe {
            libc::kill(self.pid, libc::SIGKILL);
            libc::waitpid(self.pid, &mut 0, 0);
        }
    }
}
/// Runs these targets one after the other. Those that wait for their turn get ready, a few at a time. Returns the ones that
/// failed, and the number of those that ran.
fn each(o: &Options, loaded: Loaded, all: &[(Target, Crate)], fail_fast: bool) -> anyhow::Result<(Vec<String>, usize)> {
    let ahead = std::thread::available_parallelism().map_or(1, |n| n.get()).min(AHEAD);
    let (mut ready, mut failed) = (VecDeque::<Apart>::new(), vec![]);
    for (i, (t, _)) in all.iter().enumerate() {
        while i + ready.len() < all.len() && (ready.is_empty() || ready.len() < ahead && room(SPARE)) {
            let (t, k) = &all[i + ready.len()];
            let (turn, theirs) = UnixStream::pair()?;
            match unsafe { libc::fork() } {
                0 => {
                    unsafe {
                        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
                    }
                    memory::separate();
                    drop(turn);
                    let mut turn = Turn(theirs, false);
                    let code = catch_unwind(AssertUnwindSafe(|| run(o, loaded, *k, t, &mut turn)));
                    turn.wait();
                    std::process::exit(match code {
                        Ok(Ok(c)) => c,
                        Ok(Err(e)) => {
                            eprintln!("Error: {e:?}");
                            FAILED
                        }
                        Err(_) => FAILED,
                    })
                }
                -1 => return Err(std::io::Error::last_os_error().into()),
                pid => ready.push_back(Apart { pid, turn }),
            }
        }
        if !o.quiet {
            eprintln!("[kaochbuan] {}", t.title());
        }
        if ready.pop_front().context("process of the target")?.run() != 0 {
            failed.push(t.title());
            if fail_fast {
                ready.into_iter().for_each(Apart::stop);
                return Ok((failed, i + 1));
            }
        }
    }
    Ok((failed, all.len()))
}
/// Processes that run or get ready at the same time, at most: beyond, the first ones wait more than they gain.
const AHEAD: usize = 8;
/// Memory that must remain, in bytes, to get another one ready.
const SPARE: u64 = 4 << 30;

/// Are there at least `bytes` of memory left?
fn room(bytes: u64) -> bool {
    let info = std::fs::read_to_string("/proc/meminfo").unwrap_or_default();
    let free =
        info.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.trim().strip_suffix(" kB")?.parse::<u64>().ok());
    free.is_none_or(|kb| kb * 1024 > bytes)
}

/// The targets to run with their crate, and what is left out, with the reason.
fn sort_out(front: &Front, all: Vec<Target>, whole: bool) -> (Vec<(Target, Crate)>, Vec<String>) {
    let db = &front.db;
    let (mut kept, mut skipped) = (vec![], vec![]);
    for t in all {
        let Some(k) = t.find(front) else {
            skipped.push(format!("{}: not found by rust-analyzer", t.title()));
            continue;
        };
        if let Some(f) = t.features.iter().find(|f| !harness::has_feature(db, k.into(), f)) {
            skipped.push(format!("{}: needs the feature `{f}`", t.title()));
            continue;
        }
        if t.kind == "test" && mentions(db, k, |t| t.contains("CARGO_BIN_EXE_") || t.contains("cargo_bin")) {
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

/// What a command asks, and the targets that it names.
pub struct Request {
    asked: Asked,
    targets: Vec<Target>,
}
impl Request {
    pub fn new(args: &[String], cwd: &Path, env: &Env) -> anyhow::Result<Request> {
        Request::of(parse(args, cwd)?, env)
    }
    fn of(asked: Asked, env: &Env) -> anyhow::Result<Request> {
        let mut all = targets(&asked.options.project, &asked.packages, env)?;
        let only = &asked.targets;
        for (kind, name) in only {
            if !all.iter().any(|t| t.kind == *kind && name.as_ref().is_none_or(|n| *n == t.name)) {
                bail!(
                    "no target with tests for `--{kind}{}`",
                    name.as_ref().map_or(String::new(), |n| format!(" {n}"))
                );
            }
        }
        all.retain(|t| {
            only.is_empty() || only.iter().any(|(k, n)| t.kind == *k && n.as_ref().is_none_or(|n| *n == t.name))
        });
        Ok(Request { asked, targets: all })
    }
    pub fn options(&self) -> &Options {
        &self.asked.options
    }
    /// Runs its tests in this process, a session: the project and the machine are those of the base.
    pub fn session(&self, front: *mut Front, vm: *mut Machine<'static>) -> anyhow::Result<i32> {
        self.launch(Loaded { front, vm }, true)
    }
    /// `ahead`: the base has already prepared what it could.
    fn launch(&self, loaded: Loaded, ahead: bool) -> anyhow::Result<i32> {
        let Asked { options: o, targets: only, fail_fast, .. } = &self.asked;
        let (all, mut skipped) = sort_out(unsafe { &*loaded.front }, self.targets.clone(), only.is_empty());
        if !ahead {
            loaded.prepare(&all)?;
        }
        if o.watch {
            for s in &skipped {
                eprintln!("[kaochbuan] not run: {s}");
            }
            return watch::all(o, loaded, all);
        }
        let (failed, done) = each(o, loaded, &all, *fail_fast)?;
        skipped.extend(all[done..].iter().map(|t| format!("{}: after a failure (see `--no-fail-fast`)", t.0.title())));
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
}

/// `args`: `test` and what follows.
pub fn main(args: &[String]) -> anyhow::Result<i32> {
    let t = Instant::now();
    let asked = parse(&args[1..], &std::env::current_dir()?)?;
    if asked.options.service {
        return crate::client::run(&asked.options, args);
    }
    let r = Request::of(asked, &std::env::vars_os().collect::<Vec<_>>())?;
    let o = r.options();
    let front = load(&o.project)?;
    kaochbuan::names::resolve(&front.db, None);
    if !o.quiet {
        eprintln!("[kaochbuan] project loaded in {:.1?}", t.elapsed());
    }
    check::start(o);
    r.launch(Loaded::new(front)?, false)
}
