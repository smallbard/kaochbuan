//! Native bridge: runs the hot functions of the chosen dependencies as release code.
//!
//! For each function, a one-line Rust wrapper is written, compiled by Cargo with the same versions and options
//! as the project, then loaded. Meanwhile, the function remains interpreted. A `dyn` object of the program
//! is presented to native code by a proxy, which calls the machine back for each method.
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, HashMap, HashSet},
    ffi::CString,
    fmt::Write,
    hash::{Hash, Hasher},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::mpsc::{RecvTimeoutError, Sender, channel},
    time::{Duration, SystemTime},
};

use base_db::Crate;
use hir_def::{
    AdtId, AssocItemId, DefWithBodyId, FunctionId, HasModule, ItemContainerId, Lookup, ModuleDefId, StaticId, TraitId,
    find_path::{FindPathConfig, PrefixKind, find_path},
    item_scope::ItemInNs,
    nameres::crate_def_map,
    signatures::{FunctionSignature, StaticFlags, StaticSignature, StructSignature},
};
use hir_expand::mod_path::PathKind;
use hir_ty::next_solver::{GenericArgs, Region, Ty, TyKind};
use rustc_type_ir::{ExistentialPredicate, inherent::IntoKind};

use crate::{
    Res, bail,
    codegen::{
        bytecode::{Code, Entry, Lp, Op, VTable, Val},
        generate::{To, resolve},
        values::{Kind, Num},
    },
    il::*,
    runtime::machine::{Fault, Handle, Key, Machine},
};

/// `f(arguments, result, message)`: 0 success, 1 native panic, 2 panic of the program to be continued.
type Wrapper = unsafe extern "C" fn(*const *mut u8, *mut u8, *mut [usize; 3]) -> u8;
struct Want {
    id: usize,
    line: String,
    proxies: Vec<(TraitId, String)>,
}
impl Want {
    /// Full text, which identifies a bridge that is already compiled.
    fn key(&self) -> String {
        format!("{}{}", self.line, self.proxies.iter().map(|p| p.1.as_str()).collect::<String>())
    }
}
struct Target<'db> {
    e: &'db Entry<'db>,
    sizes: Vec<(usize, usize)>,
}

pub struct Bridge<'db> {
    crates: Vec<Crate>,
    from: Crate,
    /// Also accepts the functions that touch mutable statics: the native state is then separate.
    forced: HashSet<Crate>,
    asked: RefCell<HashSet<usize>>,
    targets: RefCell<Vec<Target<'db>>>,
    /// Bridges already compiled, by the text of their wrapper.
    known: HashMap<String, (Wrapper, Vec<(usize, usize)>)>,
    methods: RefCell<HashMap<usize, FunctionId>>,
    queue: Sender<Want>,
    pub installed: Cell<u32>,
    /// A refused function was already mentioned.
    refused: Cell<bool>,
}

const HEAD: &str = r#"#![allow(warnings)]
use std::{mem::{ManuallyDrop, MaybeUninit, align_of, size_of}, panic::{AssertUnwindSafe, catch_unwind, resume_unwind}, ptr::{read, write}};
struct PanicVm;
pub static mut CALLBACK: Option<unsafe extern "C" fn(usize, usize, usize, *const *mut u8, *mut u8) -> u8> = None;
pub static mut MACHINE: usize = 0;
#[unsafe(no_mangle)] pub unsafe extern "C" fn kao_init(m: usize, f: unsafe extern "C" fn(usize, usize, usize, *const *mut u8, *mut u8) -> u8) { unsafe { MACHINE = m; CALLBACK = Some(f); } }
unsafe fn call_back(vt: usize, m: usize, a: &[*mut u8], r: *mut u8) { unsafe { if CALLBACK.unwrap()(MACHINE, vt, m, a.as_ptr(), r) != 0 { resume_unwind(Box::new(PanicVm)); } } }
fn guarded(o: *mut [usize; 3], f: impl FnOnce()) -> u8 { match catch_unwind(AssertUnwindSafe(f)) { Ok(()) => 0, Err(p) => { if p.is::<PanicVm>() { return 2; } let (k, s): (usize, String) = match p.downcast::<String>() { Ok(s) => (1, *s), Err(p) => (0, p.downcast_ref::<&'static str>().map_or("Box<dyn Any>".into(), |s| s.to_string())) }; let s = Box::leak(s.into_boxed_str()); unsafe { *o = [s.as_ptr() as usize, s.len(), k]; } 1 } } }
"#;

/// Direct dependencies of the project, as Cargo resolved them: lines of `Cargo.toml`.
fn dependencies(project: &Path, bin: &str) -> Res<(String, u64)> {
    let out = Command::new("cargo")
        .args(["metadata", "--format-version", "1", "--offline"])
        .current_dir(project)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !out.status.success() {
        bail!("cargo metadata: {}", String::from_utf8_lossy(&out.stderr));
    }
    let m: serde_json::Value = serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
    let list = |v: &serde_json::Value| v.as_array().cloned().unwrap_or_default();
    let same = |a: &str| a.replace('-', "_") == bin.replace('-', "_");
    let packages = list(&m["packages"]);
    let root = packages
        .iter()
        .find(|p| {
            list(&p["targets"])
                .iter()
                .any(|t| t["name"].as_str().is_some_and(same) && list(&t["kind"]).iter().any(|k| k == "bin"))
        })
        .ok_or_else(|| format!("package of binary {bin} not found"))?;
    let nodes = list(&m["resolve"]["nodes"]);
    let node = |id: &serde_json::Value| nodes.iter().find(|n| &n["id"] == id);
    let (mut text, mut newest) = (String::new(), 0);
    for d in list(&node(&root["id"]).ok_or("missing resolution")?["deps"]) {
        if !list(&d["dep_kinds"]).iter().any(|k| k["kind"].is_null()) {
            continue;
        }
        let Some(p) = packages.iter().find(|p| p["id"] == d["pkg"]) else { continue };
        let features = node(&p["id"]).map_or("[]".into(), |n| n["features"].to_string());
        let dir = Path::new(p["manifest_path"].as_str().unwrap_or_default()).parent().unwrap_or(Path::new("/"));
        // A local dependency can change: its date is part of the identity of the bridge.
        let source = if p["source"].is_null() {
            newest = newest.max(newest_in(dir));
            format!("path = {dir:?}")
        } else {
            format!("version = \"={}\"", p["version"].as_str().unwrap_or("*"))
        };
        let _ = writeln!(
            text,
            "{} = {{ package = {}, {source}, default-features = false, features = {features} }}",
            d["name"].as_str().unwrap_or_default(),
            p["name"]
        );
    }
    Ok((text, newest))
}
fn newest_in(dir: &Path) -> u64 {
    std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.file_name() != "target" && !e.file_name().to_string_lossy().starts_with('.'))
        .map(|e| match e.metadata() {
            Ok(m) if m.is_dir() => newest_in(&e.path()),
            Ok(m) => m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(SystemTime::UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos() as u64),
            Err(_) => 0,
        })
        .max()
        .unwrap_or(0)
}

/// Loaded library: its wrappers, in the order of the file.
unsafe fn open(path: &Path, m: Handle) -> Option<Vec<(Wrapper, Vec<(usize, usize)>)>> {
    unsafe {
        let h = libc::dlopen(CString::new(path.to_str()?).ok()?.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
        if h.is_null() {
            return None;
        }
        let sym = |n: &std::ffi::CStr| {
            let p = libc::dlsym(h, n.as_ptr());
            (!p.is_null()).then_some(p)
        };
        let init: unsafe extern "C" fn(
            usize,
            unsafe extern "C" fn(usize, usize, usize, *const *mut u8, *mut u8) -> u8,
        ) = std::mem::transmute(sym(c"kao_init")?);
        let count: extern "C" fn() -> usize = std::mem::transmute(sym(c"kao_count")?);
        let get: unsafe extern "C" fn(usize, *mut usize) -> Wrapper = std::mem::transmute(sym(c"kao_bridge")?);
        init(m.raw(), callback);
        Some(
            (0..count())
                .map(|i| {
                    let mut s = [0usize; 2];
                    let f = get(i, s.as_mut_ptr());
                    (f, std::slice::from_raw_parts(s[0] as *const (usize, usize), s[1]).to_vec())
                })
                .collect(),
        )
    }
}

struct Builder {
    dir: PathBuf,
    deps: String,
    key: String,
    machine: Handle,
}
impl Builder {
    fn index(&self) -> PathBuf {
        self.dir.join(format!("{}.index", self.key))
    }
    fn build(&self, wants: &mut Vec<Want>) -> Res<PathBuf> {
        let src = self.dir.join("src");
        let err = |e: std::io::Error| format!("{}: {e}", self.dir.display());
        std::fs::create_dir_all(&src).map_err(err)?;
        // Same profile as development, for the same `cfg` and checks, but optimized.
        std::fs::write(self.dir.join("Cargo.toml"), format!("[package]\nname = \"kao_bridges\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[lib]\ncrate-type = [\"cdylib\"]\n[workspace]\n[profile.dev]\nopt-level = 3\ndebug = false\nincremental = false\n[dependencies]\n{}", self.deps)).map_err(err)?;
        for _ in 0..6 {
            if wants.is_empty() {
                bail!("no function accepted");
            }
            let mut lines: Vec<(String, Vec<usize>)> = vec![];
            let mut proxies: BTreeMap<String, Vec<usize>> = BTreeMap::new();
            for w in wants.iter() {
                for (_, p) in &w.proxies {
                    proxies.entry(p.clone()).or_default().push(w.id);
                }
            }
            lines.extend(proxies);
            for (i, w) in wants.iter().enumerate() {
                lines.push((w.line.replace("§", &i.to_string()), vec![w.id]));
            }
            let table: String = (0..wants.len()).map(|i| format!("(p{i}, T{i}), ")).collect();
            let tail = format!(
                "type P = unsafe extern \"C\" fn(*const *mut u8, *mut u8, *mut [usize; 3]) -> u8;\nstatic BRIDGES: &[(P, &[(usize, usize)])] = &[{table}];\n#[unsafe(no_mangle)] pub extern \"C\" fn kao_count() -> usize {{ BRIDGES.len() }}\n#[unsafe(no_mangle)] pub unsafe extern \"C\" fn kao_bridge(i: usize, s: *mut usize) -> P {{ let p = &BRIDGES[i]; unsafe {{ *s = p.1.as_ptr() as usize; *s.add(1) = p.1.len(); }} p.0 }}\n"
            );
            let text = format!("{HEAD}{}\n{tail}", lines.iter().map(|l| l.0.as_str()).collect::<Vec<_>>().join("\n"));
            std::fs::write(src.join("lib.rs"), text).map_err(err)?;
            let out = Command::new("cargo")
                .args(["build", "--offline", "--quiet", "--message-format=short"])
                .current_dir(&self.dir)
                .env("CARGO_TARGET_DIR", self.dir.join("target"))
                .stdin(Stdio::null())
                .output()
                .map_err(err)?;
            if out.status.success() {
                let mut h = std::hash::DefaultHasher::new();
                for w in wants.iter() {
                    w.key().hash(&mut h);
                }
                let to = self.dir.join(format!("{}-{:016x}.so", self.key, h.finish()));
                std::fs::copy(self.dir.join("target/debug/libkao_bridges.so"), &to).map_err(err)?;
                return Ok(to);
            }
            // A rejected wrapper is removed; the others stay.
            let e = String::from_utf8_lossy(&out.stderr).into_owned();
            if std::env::var_os("KAO_BRIDGE_LOG").is_some() {
                eprintln!("{e}");
            }
            let first = HEAD.lines().count() + 1;
            let bad: HashSet<usize> = e
                .lines()
                .filter_map(|l| l.strip_prefix("src/lib.rs:")?.split(':').next()?.parse::<usize>().ok())
                .filter_map(|n| lines.get(n.checked_sub(first)?))
                .flat_map(|l| l.1.clone())
                .collect();
            if bad.is_empty() {
                bail!("compiling the bridge: {}", e.lines().take(5).collect::<Vec<_>>().join("; "));
            }
            wants.retain(|w| !bad.contains(&w.id));
        }
        bail!("too many rejected wrappers")
    }
    fn run(self, rx: std::sync::mpsc::Receiver<Want>) {
        while let Ok(w) = rx.recv() {
            let mut wants = vec![w];
            // Requests arrive in bursts: a single compilation for all of them.
            loop {
                match rx.recv_timeout(Duration::from_millis(200)) {
                    Ok(w) => wants.push(w),
                    Err(RecvTimeoutError::Timeout) => break,
                    Err(RecvTimeoutError::Disconnected) => return,
                }
            }
            // The rejected ones leave the list.
            let asked = wants.len();
            let done = self.build(&mut wants).and_then(|so| {
                let v = unsafe { open(&so, self.machine) }.ok_or("loading the bridge")?;
                let old = std::fs::read_to_string(self.index()).unwrap_or_default();
                let new: String =
                    wants.iter().enumerate().map(|(i, w)| format!("{}\t{i}\t{}\n", so.display(), w.key())).collect();
                std::fs::write(self.index(), old + &new).map_err(|e| e.to_string())?;
                Ok(v)
            });
            match done {
                Ok(v) => {
                    let m = self.machine.get();
                    m.locked(|| {
                        if let Some(b) = &m.bridge {
                            for (w, (f, sizes)) in wants.iter().zip(v) {
                                b.install(m, w.id, f, &sizes);
                            }
                        }
                    });
                }
                Err(e) => eprintln!("[kaochbuan] --native: {asked} function(s) remain interpreted: {e}"),
            }
        }
    }
}

/// Call of a method of an object of the program by native code. 1: the program panicked or is stopping.
unsafe extern "C" fn callback(m: usize, vt: usize, method: usize, args: *const *mut u8, ret: *mut u8) -> u8 {
    let m = unsafe { Handle::from_raw(m) };
    let m = m.get();
    m.inside(|| unsafe {
        let b = m.bridge.as_ref().expect("open bridge");
        let v = &*(vt as *const VTable<'static>);
        let r = if method == DROP {
            // End of life of a `Box<dyn …>`: the content, then its memory.
            let data = *args;
            let r = match crate::runtime::ffi::entry_of(v.drop) {
                Some(e) => {
                    let mut unit = 0u128;
                    m.exec(e, &[&raw const data as *const u8], &raw mut unit as *mut u8)
                }
                None => Ok(()),
            };
            if v.size != 0 {
                std::alloc::dealloc(data, std::alloc::Layout::from_size_align_unchecked(v.size, v.align));
            }
            r
        } else {
            // The proxy passes one address per parameter of the method; the caller's location, which it does not know, is
            // an additional argument, left empty.
            let target = m.locked(|| {
                let f = b.methods.borrow()[&method];
                match resolve(&m.cx, f, GenericArgs::new_from_slice(&[v.ty.into()]))? {
                    To::Inst(i) => {
                        let e = m.entry(i);
                        Ok((e, m.code(e)?.args.len() - matches!(i, Inst::Fn(f, _) if m.tracked(f)) as usize))
                    }
                    _ => Err("native method behind a proxy".to_owned()),
                }
            });
            target.map_err(Fault::Error).and_then(|(e, n)| {
                let a: Vec<*const u8> = (0..n).map(|i| *args.add(i) as *const u8).collect();
                m.exec(e, &a, ret)
            })
        };
        match r {
            Ok(()) => 0,
            Err(f) => {
                if !matches!(f, Fault::Panic(_)) {
                    m.fail(f);
                }
                1
            }
        }
    })
}
const DROP: usize = usize::MAX;

/// Writes the types as they can be named from the bridge; `None`: impossible.
struct Names<'a, 'db> {
    m: &'a Machine<'db>,
    from: Crate,
    life: &'static str,
}
impl<'db> Names<'_, 'db> {
    fn path(&self, d: ModuleDefId) -> Option<String> {
        let db = self.m.cx.db;
        let item = match d {
            ModuleDefId::FunctionId(_) => ItemInNs::Values(d),
            _ => ItemInNs::Types(d),
        };
        let p = find_path(
            db,
            item,
            crate_def_map(db, self.from).root_module_id(),
            PrefixKind::Plain,
            true,
            FindPathConfig {
                prefer_no_std: false,
                prefer_prelude: false,
                prefer_absolute: false,
                allow_unstable: false,
            },
        )?;
        // A name of the program itself does not exist in the bridge.
        if !matches!(p.kind, PathKind::Plain | PathKind::Abs) || d.module(db)?.krate(db) == self.from {
            return None;
        }
        let s = p.display(db, syntax::Edition::Edition2024).to_string();
        let s = s.trim_start_matches("::").to_owned();
        if s.contains("::") { Some(format!("::{s}")) } else { Some(s) }
    }
    fn args(&self, a: GenericArgs<'db>, lifetimes: usize) -> Option<String> {
        let mut v: Vec<String> = vec![self.life.trim().to_owned(); lifetimes];
        for a in a {
            if let Some(t) = a.ty() {
                if let TyKind::Adt(d, _) = t.kind()
                    && let AdtId::StructId(s) = d.def_id()
                    && StructSignature::of(self.m.cx.db, s).name.as_str() == "Global"
                {
                    continue;
                }
                v.push(self.ty(t)?);
            } else if let Some(c) = a.konst() {
                v.push(self.m.cx.len(c).ok()?.to_string());
            }
        }
        Some(if v.is_empty() { String::new() } else { format!("<{}>", v.join(", ")) })
    }
    fn ty(&self, t: Ty<'db>) -> Option<String> {
        let amp =
            |m: bool| format!("&{}{}", if self.life == "'_" { "" } else { "'static " }, if m { "mut " } else { "" });
        Some(match t.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never => match format!("{t:?}").as_str() {
                s if s.chars().all(|c| c.is_alphanumeric() || c == '!') => s.to_owned(),
                _ => return None,
            },
            TyKind::Ref(_, t, m) => amp(!m.is_not()) + &self.ty(t)?,
            TyKind::RawPtr(t, m) => format!("*{} {}", if m.is_not() { "const" } else { "mut" }, self.ty(t)?),
            TyKind::Slice(t) => format!("[{}]", self.ty(t)?),
            TyKind::Array(t, n) => format!("[{}; {}]", self.ty(t)?, self.m.cx.len(n).ok()?),
            TyKind::Tuple(ts) => {
                let v = ts.iter().map(|t| self.ty(t)).collect::<Option<Vec<_>>>()?;
                format!("({}{})", v.join(", "), if v.len() == 1 { "," } else { "" })
            }
            TyKind::Adt(a, args) => {
                let lifetimes = args.iter().filter(|a| a.region().is_some()).count();
                self.path(ModuleDefId::AdtId(a.def_id()))? + &self.args(args, lifetimes)?
            }
            TyKind::Dynamic(..) => self
                .path(ModuleDefId::TraitId(principal(t)?))
                .map(|p| format!("(dyn {p}{})", if self.life == "'_" { "" } else { " + 'static" }))?,
            _ => return None,
        })
    }
}
/// Trait of a `dyn Trait` without parameter or associated type.
fn principal(t: Ty<'_>) -> Option<TraitId> {
    let TyKind::Dynamic(p, _) = t.kind() else { return None };
    let mut found = None;
    for p in p {
        match p.skip_binder() {
            ExistentialPredicate::Trait(t) if t.args.is_empty() => found = Some(t.def_id.0),
            ExistentialPredicate::AutoTrait(_) => {}
            _ => return None,
        }
    }
    found
}

impl<'db> Bridge<'db> {
    /// `natives`: names of the dependencies to run natively; a final `!` accepts their mutable statics.
    pub fn open(m: &Machine<'db>, project: &Path, bin: &str, natives: &[String]) -> Res<Box<Self>> {
        let db = m.cx.db;
        let from = m.cx.env.krate;
        let (mut crates, mut forced) = (vec![], HashSet::new());
        for n in natives {
            let name = n.trim_end_matches('!').replace('-', "_");
            let k = from
                .data(db)
                .dependencies
                .iter()
                .find(|d| d.name.as_str() == name)
                .map(|d| d.crate_id)
                .ok_or_else(|| format!("{name} is not a direct dependency of {bin}"))?;
            crates.push(k);
            if n.ends_with('!') {
                forced.insert(k);
            }
        }
        let (deps, newest) = dependencies(project, bin)?;
        let rustc = Command::new("rustc").arg("-vV").output().map_or_default(|o| o.stdout);
        let mut h = std::hash::DefaultHasher::new();
        (HEAD, &deps, newest, rustc).hash(&mut h);
        let dir = project.join("target/kaochbuan/bridges");
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        if let Ok(l) = std::fs::read(project.join("Cargo.lock")) {
            l.hash(&mut h);
            let _ = std::fs::write(dir.join("Cargo.lock"), l);
        }
        let b = Builder { dir, deps, key: format!("{:016x}", h.finish()), machine: Handle::new(m) };
        let (mut known, mut libs) = (HashMap::new(), HashMap::new());
        for l in std::fs::read_to_string(b.index()).unwrap_or_default().lines() {
            let mut w = l.splitn(3, '\t');
            let (Some(so), Some(i), Some(line)) = (w.next(), w.next().and_then(|i| i.parse::<usize>().ok()), w.next())
            else {
                continue;
            };
            let lib = libs.entry(so.to_owned()).or_insert_with(|| unsafe { open(Path::new(so), b.machine) });
            if let Some(p) = lib.as_ref().and_then(|l| l.get(i)) {
                known.insert(line.to_owned(), p.clone());
            }
        }
        let (queue, rx) = channel();
        std::thread::Builder::new().name("bridges".into()).spawn(move || b.run(rx)).map_err(|e| e.to_string())?;
        Ok(Box::new(Bridge {
            crates,
            from,
            forced,
            asked: Default::default(),
            targets: Default::default(),
            known,
            methods: Default::default(),
            queue,
            installed: Cell::new(0),
            refused: Cell::new(false),
        }))
    }
    pub fn runs(&self, k: Crate) -> bool {
        self.crates.contains(&k)
    }
    fn listed(&self, m: &Machine<'db>, e: &Entry<'db>) -> Option<FunctionId> {
        match e.inst {
            Inst::Fn(f, _) if self.crates.contains(&f.krate(m.cx.db)) => Some(f),
            _ => None,
        }
    }

    /// First encounter: takes a bridge already compiled during a previous run.
    pub fn reuse(&self, m: &Machine<'db>, e: &'db Entry<'db>) {
        if self.known.is_empty() || self.listed(m, e).is_none() {
            return;
        }
        let Ok((want, sizes)) = self.describe(m, e) else { return };
        let Some((f, got)) = self.known.get(&want.key()) else { return };
        self.asked.borrow_mut().insert(e as *const _ as usize);
        self.targets.borrow_mut().push(Target { e, sizes });
        self.install(m, want.id, *f, got);
    }
    /// Hot function: asks for its compilation, only once.
    pub fn ask(&self, m: &Machine<'db>, e: &'db Entry<'db>) {
        if self.listed(m, e).is_none() || !self.asked.borrow_mut().insert(e as *const _ as usize) {
            return;
        }
        match self.describe(m, e) {
            Ok((want, sizes)) => {
                self.targets.borrow_mut().push(Target { e, sizes });
                let _ = self.queue.send(want);
            }
            Err(why) => {
                let all = std::env::var_os("KAO_BRIDGE_LOG").is_some();
                if all || !self.refused.replace(true) {
                    eprintln!(
                        "[kaochbuan] --native: {} remains interpreted: {why}{}",
                        m.name(&e.inst),
                        if all { "" } else { " (KAO_BRIDGE_LOG=1 shows the others)" }
                    );
                }
            }
        }
    }

    /// Wrapper of a function, and expected sizes of its arguments, then of its result.
    fn describe(&self, m: &Machine<'db>, e: &Entry<'db>) -> Res<(Want, Vec<(usize, usize)>)> {
        let Inst::Fn(f, ga) = e.inst else { bail!("function expected") };
        let (cx, db) = (&m.cx, m.cx.db);
        let n = Names { m, from: self.from, life: "'static" };
        let body = m.body(Key::Item(DefWithBodyId::FunctionId(f).into()));
        let body = (*body).as_ref().map_err(|e| e.clone())?;
        if m.tracked(f) {
            bail!("depends on the location of the caller");
        }
        if !self.forced.contains(&f.krate(db))
            && let Some(s) = self.private_state(m, f)?
        {
            bail!("uses {s}");
        }
        let tys: Vec<Ty<'db>> = body.locals[..=body.args].iter().map(|t| cx.subst(*t, ga)).collect();
        let mut proxies = vec![];
        let (mut reads, mut pass, mut table, mut sizes) = (String::new(), vec![], String::new(), vec![]);
        for (i, t) in tys.iter().enumerate().skip(1).chain([(0, &tys[0])]) {
            let l = cx.layout(*t)?;
            sizes.push((l.size.bytes_usize(), l.align.bytes() as usize));
            let name = n.ty(*t).ok_or_else(|| format!("type that cannot be named: {t:?}"))?;
            let _ = write!(table, "(size_of::<{name}>(), align_of::<{name}>()), ");
            // A `dyn` is accepted only as an argument, directly behind a reference or a box.
            let object = (i != 0)
                .then(|| match t.kind() {
                    TyKind::Ref(_, o, m) => principal(o).map(|p| (p, if m.is_not() { "&*" } else { "&mut *" })),
                    TyKind::Adt(a, args) if t.is_box() => {
                        let _ = a;
                        args.as_slice()[0].ty().and_then(principal).map(|p| (p, ""))
                    }
                    _ => None,
                })
                .flatten();
            if i == 0 {
                let _ = write!(reads, "let v: {name} = ");
                continue;
            }
            pass.push(format!("x{i}"));
            let k = i - 1;
            match object {
                Some((tr, how)) => {
                    self.proxy(m, tr, &mut proxies)?;
                    let make = format!(
                        "M{:x} {{ data: d[0] as *mut u8, vt: d[1], owned: {} }}",
                        number(&n.path(ModuleDefId::TraitId(tr)).ok_or("trait that cannot be named")?),
                        how.is_empty()
                    );
                    let _ = write!(
                        reads,
                        "let d = read(*a.add({k}) as *const [usize; 2]); let x{i}: {name} = {}; ",
                        if how.is_empty() {
                            format!("Box::new({make})")
                        } else {
                            format!("{how}Box::leak(Box::new({make}))")
                        }
                    );
                }
                None => {
                    clean(m, *t, &mut HashSet::new(), 0)?;
                    let _ = write!(reads, "let x{i}: {name} = read(*a.add({k}) as *const {name}); ");
                }
            }
        }
        clean(m, tys[0], &mut HashSet::new(), 0)?;
        let sig = FunctionSignature::of(db, f);
        let own = sig.name.as_str();
        let path = match f.lookup(db).container {
            ItemContainerId::ModuleId(_) => {
                n.path(ModuleDefId::FunctionId(f)).ok_or("function that cannot be named")?
            }
            ItemContainerId::ImplId(i) => {
                let me = n
                    .ty(cx.subst(db.impl_self_ty(i).instantiate_identity().skip_norm_wip(), ga))
                    .ok_or("type of the implementation cannot be named")?;
                match db.impl_trait(i) {
                    None => {
                        let root = crate_def_map(db, self.from).root_module_id();
                        if !AssocItemId::FunctionId(f).assoc_visibility(db).is_visible_from(db, root) {
                            bail!("private method");
                        }
                        format!("<{me}>::{own}")
                    }
                    Some(t) => {
                        if cx.it().lang_items().Drop == Some(t.skip_binder().def_id.0) {
                            bail!("destructor");
                        }
                        let t = cx.subst(t.instantiate_identity().skip_norm_wip(), ga);
                        let args = GenericArgs::new_from_iter(t.args.iter().skip(1));
                        format!(
                            "<{me} as {}{}>::{own}",
                            n.path(ModuleDefId::TraitId(t.def_id.0)).ok_or("trait that cannot be named")?,
                            n.args(args, 0).ok_or("trait parameters")?
                        )
                    }
                }
            }
            _ => bail!("default method of a trait"),
        };
        // The name of the result was written last: the call completes the line.
        let line = format!(
            "pub unsafe extern \"C\" fn p§(a: *const *mut u8, r: *mut u8, o: *mut [usize; 3]) -> u8 {{ guarded(o, || unsafe {{ {reads}{path}({}); write(r as *mut _, v); }}) }} static T§: &[(usize, usize)] = &[{table}];",
            pass.join(", ")
        );
        Ok((Want { id: self.targets.borrow().len(), line, proxies }, sizes))
    }

    /// Proxy of a trait: each method calls the machine back.
    fn proxy(&self, m: &Machine<'db>, t: TraitId, out: &mut Vec<(TraitId, String)>) -> Res<()> {
        if out.iter().any(|p| p.0 == t) {
            return Ok(());
        }
        let db = m.cx.db;
        let n = Names { m, from: self.from, life: "'_" };
        let k = format!("{:x}", number(&n.path(ModuleDefId::TraitId(t)).ok_or("trait that cannot be named")?));
        let mut s = format!(
            "struct M{k} {{ data: *mut u8, vt: usize, owned: bool }} unsafe impl Send for M{k} {{}} unsafe impl Sync for M{k} {{}} impl Drop for M{k} {{ fn drop(&mut self) {{ if self.owned {{ unsafe {{ call_back(self.vt, {DROP}, &[self.data], std::ptr::null_mut()) }} }} }} }} "
        );
        for t in hir_ty::utils::all_super_traits(db, t) {
            let name = hir_def::signatures::TraitSignature::of(db, *t).name.as_str().to_owned();
            if hir_def::signatures::TraitSignature::of(db, *t).flags.contains(hir_def::signatures::TraitFlags::AUTO)
                || name == "Sized"
            {
                continue;
            }
            let path = n.path(ModuleDefId::TraitId(*t)).ok_or_else(|| format!("trait {name} cannot be named"))?;
            let unsafety = if hir_def::signatures::TraitSignature::of(db, *t)
                .flags
                .contains(hir_def::signatures::TraitFlags::UNSAFE)
            {
                "unsafe "
            } else {
                ""
            };
            let _ = write!(s, "{unsafety}impl {path} for M{k} {{ ");
            for (_, it) in &t.trait_items(db).items {
                let AssocItemId::FunctionId(f) = *it else { bail!("{name} has an associated type or constant") };
                let sig = FunctionSignature::of(db, f);
                let types = db
                    .callable_item_signature(hir_def::CallableDefId::FunctionId(f))
                    .instantiate_identity()
                    .skip_norm_wip();
                let types = m.cx.open(types);
                let inputs = types.inputs();
                let by_ref = inputs.first().and_then(|t| match t.kind() {
                    TyKind::Ref(_, s, m) if matches!(s.kind(), TyKind::Param(p) if p.index == 0) => Some(!m.is_not()),
                    _ => None,
                });
                let Some(by_mut) = by_ref else {
                    if sig.has_body() {
                        continue;
                    }
                    bail!("method {} of {name} without &self", sig.name.as_str())
                };
                let mut list = vec![];
                for (i, t) in inputs.iter().enumerate().skip(1) {
                    clean(m, *t, &mut HashSet::new(), 0)?;
                    list.push(format!("mut x{i}: {}", n.ty(*t).ok_or("method argument that cannot be named")?));
                }
                clean(m, types.output(), &mut HashSet::new(), 0)?;
                let ret = n.ty(types.output()).ok_or("method result that cannot be named")?;
                let number = number(&format!("{path}::{}", sig.name.as_str()));
                self.methods.borrow_mut().insert(number, f);
                let holds: String =
                    (1..inputs.len()).map(|i| format!("let mut x{i} = ManuallyDrop::new(x{i}); ")).collect();
                let ptrs: String = (1..inputs.len()).map(|i| format!(", &raw mut x{i} as *mut u8")).collect();
                let _ = write!(
                    s,
                    "{}fn {}(&{}self{}{}) -> {ret} {{ unsafe {{ let mut s = self.data; let mut r = MaybeUninit::uninit(); {holds}call_back(self.vt, {number}, &[&raw mut s as *mut u8{ptrs}], r.as_mut_ptr() as *mut u8); r.assume_init() }} }} ",
                    if sig.is_unsafe() { "unsafe " } else { "" },
                    sig.name.as_str(),
                    if by_mut { "mut " } else { "" },
                    if list.is_empty() { "" } else { ", " },
                    list.join(", ")
                );
            }
            s.push_str("} ");
        }
        out.push((t, s));
        Ok(())
    }

    /// What the bridge would duplicate: mutable static reached by `f` inside its crate, or C code of the
    /// project, of which the bridge would link its own copy.
    fn private_state(&self, m: &Machine<'db>, f: FunctionId) -> Res<Option<String>> {
        let db = m.cx.db;
        let home = f.krate(db);
        let mutable = |s: StaticId| {
            let sig = StaticSignature::of(db, s);
            sig.flags.contains(StaticFlags::MUTABLE)
                || crate::front::find::static_info(db, s).thread_local
                || m.body(Key::Item(DefWithBodyId::StaticId(s).into()))
                    .as_ref()
                    .as_ref()
                    .map_or(true, |b| has_cell(m, m.cx.norm(b.locals[0]), &mut HashSet::new()))
        };
        let (mut seen, mut todo) = (
            HashSet::from([Key::Item(DefWithBodyId::FunctionId(f).into())]),
            vec![Key::Item(DefWithBodyId::FunctionId(f).into())],
        );
        while let Some(k) = todo.pop() {
            if seen.len() > 400 {
                bail!("too many functions to examine");
            }
            let body = m.body(k);
            let Ok(body) = &*body else { bail!("a called function cannot be translated") };
            let mut found = None;
            let mut visit = |c: &Const<'db>| match c {
                Const::Static(s) if mutable(*s) => {
                    found = Some(format!("the mutable static {}", StaticSignature::of(db, *s).name.as_str()));
                }
                Const::Promoted(o, e) => {
                    let k = Key::Inline(*o, *e, true);
                    if seen.insert(k) {
                        todo.push(k);
                    }
                }
                _ => {}
            };
            for b in &body.blocks {
                b.constants(&mut visit);
            }
            if found.is_some() {
                return Ok(found);
            }
            for b in &body.blocks {
                if let Term::Call { func: Callee::Fn(g, _), .. } = &b.term
                    && matches!(g.lookup(db).container, ItemContainerId::ExternBlockId(_))
                    && m.extern_fn(*g).is_ok_and(|p| m.foreign.owns(p))
                {
                    return Ok(Some(format!("the C code {}", FunctionSignature::of(db, *g).name.as_str())));
                }
                if let Term::Call { func: Callee::Fn(g, _), .. } = &b.term
                    && g.krate(db) == home
                    && FunctionSignature::of(db, *g).has_body()
                {
                    let k = Key::Item(DefWithBodyId::FunctionId(*g).into());
                    if seen.insert(k) {
                        todo.push(k);
                    }
                }
            }
        }
        Ok(None)
    }

    /// Replaces the entry by the native call, if the sizes seen by rustc are those of the machine.
    fn install(&self, m: &Machine<'db>, id: usize, f: Wrapper, got: &[(usize, usize)]) {
        let (e, same) = {
            let t = self.targets.borrow();
            (t[id].e, t[id].sizes == got)
        };
        if !same {
            eprintln!(
                "[kaochbuan] {}: sizes differ between rustc and the VM, the function remains interpreted",
                m.name(&e.inst)
            );
            return;
        }
        let Ok(c) = m.code(e) else { return };
        let slot = |at: u32| Lp { base: at, steps: [].into() };
        let state = c.frame.next_multiple_of(16) as u32;
        let (ret, count) = (c.ret, c.args.len());
        let h = Handle::new(m);
        let call = move |a: &[*mut u8], d: *mut u8| -> Res<()> {
            let m = h.get();
            let (mut text, mut status) = ([0usize; 3], 0);
            m.outside(|| status = unsafe { f(a.as_ptr(), d, &mut text) });
            let t = m.thread();
            match t.failed.take() {
                Some(Fault::Exit(c)) => {
                    t.exiting.set(Some(c));
                    return Err("exit".into());
                }
                Some(Fault::Error(e) | Fault::Panic(e)) => return Err(e),
                None => {}
            }
            unsafe {
                *a[count] = status;
                let payload = a[count + 1] as *mut [usize; 2];
                if status == 2 {
                    *payload = t.unwound.get();
                }
                if status == 1 {
                    *payload = m.text_payload(
                        std::str::from_utf8_unchecked(std::slice::from_raw_parts(text[0] as *const u8, text[1])),
                        text[2] == 1,
                    )?;
                }
            }
            Ok(())
        };
        let mut args: Vec<Val> = c.args.iter().map(|a| Val::P(slot(a.0))).collect();
        args.extend([Val::P(slot(state)), Val::P(slot(state + 16))]);
        let mut sizes: Vec<u32> = c.args.iter().map(|a| a.1 as u32).collect();
        sizes.extend([1, 16]);
        let Some(resume) =
            crate::front::find::function(m.cx.db, base_db::LangCrateOrigin::Std, &["panic", "resume_unwind"])
        else {
            return;
        };
        let ops = vec![
            Op::Native {
                f: std::rc::Rc::new(call),
                args: args.into(),
                sizes: sizes.into(),
                d: slot(0),
                ret,
                direct: None,
            },
            Op::Switch {
                a: Val::P(slot(state)),
                t: Num { kind: Kind::U, size: 1 },
                cases: [(0, 2), (1, 3)].into(),
                other: 4,
            },
            Op::Return,
            // A native panic is new for the program; the other one, already counted, continues on its way.
            Op::Call {
                e: m.entry(Inst::Fn(resume, GenericArgs::empty())),
                args: [Val::P(slot(state + 16))].into(),
                sizes: [16].into(),
                d: slot(state + 16),
                ret: 0,
                next: 5,
                unwind: crate::codegen::bytecode::NONE,
            },
            Op::Raise { a: Val::P(slot(state + 16)), unwind: crate::codegen::bytecode::NONE },
            Op::Unreachable,
        ];
        let n: &'db Code<'db> = Box::leak(Box::new(Code {
            ops,
            frame: state as usize + 32,
            align: c.align,
            args: c.args.clone(),
            ret,
            name: c.name.clone(),
            stale: crate::codegen::shared::Shared::new(true),
            entry: crate::codegen::shared::Shared::new(Some(e)),
            ..Default::default()
        }));
        c.stale.set(true);
        e.code.set(Some(n));
        self.installed.set(self.installed.get() + 1);
        if std::env::var_os("KAO_BRIDGE_LOG").is_some() {
            eprintln!("[kaochbuan] {} is now native", c.name);
        }
    }
}
/// Number that is stable from one run to the next: a compiled bridge keeps its own.
fn number(s: &str) -> usize {
    let mut h = std::hash::DefaultHasher::new();
    s.hash(&mut h);
    (h.finish() >> 1) as usize
}

/// Rejects a type from which a `dyn` or a function pointer can be reached: their tables are not the
/// same on both sides.
fn clean<'db>(m: &Machine<'db>, t: Ty<'db>, seen: &mut HashSet<Ty<'db>>, depth: usize) -> Res<()> {
    if !seen.insert(t) {
        return Ok(());
    }
    if depth > 24 {
        bail!("type nested too deeply");
    }
    let mut go = |t: Ty<'db>| clean(m, t, seen, depth + 1);
    match t.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never => Ok(()),
        TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) | TyKind::Slice(t) | TyKind::Array(t, _) | TyKind::Pat(t, _) => {
            go(t)
        }
        TyKind::Tuple(ts) => ts.iter().try_for_each(go),
        TyKind::Adt(a, args) => {
            args.iter().filter_map(|a| a.ty()).try_for_each(&mut go)?;
            variants(m, a.def_id())?
                .into_iter()
                .try_for_each(|v| (0..m.cx.field_count(v)).try_for_each(|i| go(m.cx.field_of(v, i, args))))
        }
        _ => bail!("contains {t:?}"),
    }
}
fn variants(m: &Machine<'_>, a: AdtId) -> Res<Vec<hir_def::VariantId>> {
    Ok(match a {
        AdtId::EnumId(e) => e.enum_variants(m.cx.db).variants.values().map(|v| v.0.into()).collect(),
        a => vec![m.cx.variant(a, None)?],
    })
}
fn has_cell<'db>(m: &Machine<'db>, t: Ty<'db>, seen: &mut HashSet<Ty<'db>>) -> bool {
    if !seen.insert(t) {
        return false;
    }
    match t.kind() {
        TyKind::Slice(t) | TyKind::Array(t, _) | TyKind::Pat(t, _) => has_cell(m, t, seen),
        TyKind::Tuple(ts) => ts.iter().any(|t| has_cell(m, t, seen)),
        TyKind::Adt(a, args) => {
            matches!(a.def_id(), AdtId::StructId(s) if StructSignature::of(m.cx.db, s).name.as_str() == "UnsafeCell")
                || variants(m, a.def_id()).is_ok_and(|v| {
                    v.into_iter()
                        .any(|v| (0..m.cx.field_count(v)).any(|i| has_cell(m, m.cx.field_of(v, i, args), seen)))
                })
        }
        _ => false,
    }
}

impl<'db> Machine<'db> {
    /// Panic payload that carries this text, as `panic!` would create it in the program.
    fn text_payload(&self, s: &str, owned: bool) -> Res<[usize; 2]> {
        self.locked(|| self.text_payload_alone(s, owned))
    }
    fn text_payload_alone(&self, s: &str, owned: bool) -> Res<[usize; 2]> {
        let cx = &self.cx;
        Ok(if owned {
            let Some(a) = crate::front::find::string(cx.db) else { bail!("String not found") };
            [
                Box::into_raw(Box::new(s.to_owned())) as usize,
                self.vtable(Ty::new_adt(cx.it(), a, GenericArgs::empty()))? as usize,
            ]
        } else {
            let s: &'static str = Box::leak(s.to_owned().into_boxed_str());
            [
                Box::into_raw(Box::new(s)) as usize,
                self.vtable(Ty::new_imm_ref(cx.it(), Region::new_erased(cx.it()), Ty::new(cx.it(), TyKind::Str)))?
                    as usize,
            ]
        })
    }
}
