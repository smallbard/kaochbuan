//! C libraries of the project: those its `build.rs` compile or ask for, and those of the `#[link]`s.
//!
//! Nothing is loaded as long as all the requested symbols already exist in the process. After that, Cargo gives the
//! list again (it already compiled everything when the project was loaded) and the linker gathers the archives in a
//! single shared object, kept from one run to the next.
use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
    ffi::{CStr, CString},
    hash::{Hash, Hasher},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use crate::{Res, bail, runtime::ffi::symbol};

/// Library to link: `static=name`, `dylib:+modifier=name`, or `name`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Lib {
    pub name: String,
    pub fixed: bool,
    pub verbatim: bool,
}
impl Lib {
    fn parse(s: &str) -> Option<Lib> {
        let (kind, name) = s.split_once('=').unwrap_or(("dylib", s));
        let (kind, mods) = kind.split_once(':').unwrap_or((kind, ""));
        // `name:new`: the second one is that of the file.
        let name = name.rsplit(':').next()?.to_owned();
        (!name.is_empty() && kind != "framework").then(|| Lib {
            name,
            fixed: kind == "static",
            verbatim: mods.contains("+verbatim"),
        })
    }
    fn arg(&self) -> String {
        if self.verbatim { format!("-l:{}", self.name) } else { format!("-l{}", self.name) }
    }
    /// Matching archive in one of these folders.
    fn archive(&self, dirs: &[String]) -> Option<PathBuf> {
        if !self.fixed {
            return None;
        }
        let file = if self.verbatim { self.name.clone() } else { format!("lib{}.a", self.name) };
        dirs.iter().map(|d| Path::new(d).join(&file)).find(|p| p.is_file())
    }
}

#[derive(Default)]
pub struct Libs {
    project: Option<PathBuf>,
    state: RefCell<State>,
}
#[derive(Default)]
struct State {
    asked: Option<Res<()>>,
    dirs: Vec<String>,
    loaded: HashSet<Lib>,
    /// Global symbols that the archives hide from other objects: `dlsym` does not see them, a Rust binary does.
    hidden: HashMap<String, usize>,
}
impl State {
    fn symbol(&self, name: &str) -> Option<usize> {
        symbol(name).or_else(|| self.hidden.get(name).copied())
    }
}

impl Libs {
    pub fn of(project: &Path) -> Libs {
        Libs { project: Some(project.to_owned()), state: Default::default() }
    }
    pub fn has_project(&self) -> bool {
        self.project.is_some()
    }
    /// A library of the project is loaded.
    pub fn used(&self) -> bool {
        self.state.borrow().loaded.iter().any(|l| l.fixed)
    }
    /// Is the address in an object that we gathered? Code compiled separately would have another copy of it.
    pub fn owns(&self, p: usize) -> bool {
        let mut i: libc::Dl_info = unsafe { std::mem::zeroed() };
        unsafe {
            libc::dladdr(p as *const _, &mut i) != 0
                && !i.dli_fname.is_null()
                && Path::new(CStr::from_ptr(i.dli_fname).to_string_lossy().as_ref()).starts_with(dir())
        }
    }
    /// Address of a symbol. `link`: libraries named by the attributes of its `extern` block.
    pub fn find(&self, name: &str, link: impl FnOnce() -> Vec<Lib>) -> Res<Option<usize>> {
        if let Some(p) = symbol(name) {
            return Ok(Some(p));
        }
        let Some(project) = &self.project else { return Ok(None) };
        let mut s = self.state.borrow_mut();
        if s.asked.is_none() {
            let r = load_all(project, &mut s);
            s.asked = Some(r);
        }
        if let Some(p) = s.symbol(name) {
            return Ok(Some(p));
        }
        let new: Vec<Lib> = link().into_iter().filter(|l| !s.loaded.iter().any(|o| o.name == l.name)).collect();
        if !new.is_empty() {
            let h = load(&new, &s.dirs)?;
            s.hidden.extend(h);
            s.loaded.extend(new);
            if let Some(p) = s.symbol(name) {
                return Ok(Some(p));
            }
        }
        if let Some(Err(e)) = &s.asked {
            return Err(e.clone());
        }
        Ok(None)
    }
}

/// Gathered libraries, named by their content: two projects that link the same ones share the file.
fn dir() -> PathBuf {
    crate::front::project::cache().join("c")
}

/// Loads everything that the build scripts of the project asked to link.
fn load_all(project: &Path, s: &mut State) -> Res<()> {
    // Same command and same variables as rust-analyzer, to find the same scripts with the same options.
    // Since Rust 1.101, cargo redoes everything if `RUSTC_BOOTSTRAP` changes from one call to the next.
    let ask = |more: &[&str]| {
        Command::new("cargo")
            .args(["check", "--quiet", "--workspace", "--message-format=json", "--offline", "--keep-going"])
            .args(more)
            .arg("--target-dir")
            .arg(crate::front::project::cargo_dir())
            .envs(crate::front::project::cargo_env())
            .env("__CARGO_TEST_CHANNEL_OVERRIDE_DO_NOT_USE_THIS", "nightly")
            .current_dir(project)
            .stdin(Stdio::null())
            .output()
            .map_err(|e| format!("cargo check: {e}"))
    };
    let turn = crate::front::project::Turn::take().map_err(|e| e.to_string())?;
    let mut out = ask(&["-Zunstable-options", "--compile-time-deps", "--all-targets"])?;
    if !out.status.success() && out.stdout.is_empty() {
        out = ask(&[])?;
    }
    turn.done();
    let mut libs = vec![];
    let text = String::from_utf8_lossy(&out.stdout);
    let mut lines: Vec<&str> = text.lines().collect();
    // Cargo builds in parallel: its messages arrive in a variable order.
    lines.sort();
    for l in lines {
        let Ok(m) = serde_json::from_str::<serde_json::Value>(l) else { continue };
        if m["reason"] != "build-script-executed" {
            continue;
        }
        let list = |k: &str| {
            m[k].as_array().into_iter().flatten().filter_map(|v| Some(v.as_str()?.to_owned())).collect::<Vec<_>>()
        };
        for l in list("linked_libs").iter().filter_map(|l| Lib::parse(l)) {
            if !libs.contains(&l) {
                libs.push(l);
            }
        }
        for d in list("linked_paths") {
            let d = match d.split_once('=') {
                Some(("native" | "all", d)) => d.to_owned(),
                Some(("dependency" | "crate" | "framework", _)) => continue,
                _ => d,
            };
            if !s.dirs.contains(&d) {
                s.dirs.push(d);
            }
        }
    }
    if libs.is_empty() {
        return Ok(());
    }
    s.hidden = load(&libs, &s.dirs)?;
    s.loaded.extend(libs);
    Ok(())
}

/// File read by `include_str!` or `include_bytes!`.
pub fn included(p: &Path) -> bool {
    hir_expand::INCLUDED.lock().unwrap_or_else(|e| e.into_inner()).contains_key(&crate::front::project::logical(p))
}

/// Gathers these libraries in a shared object and loads it, visible to all the following ones. Returns its hidden symbols.
fn load(libs: &[Lib], dirs: &[String]) -> Res<HashMap<String, usize>> {
    let mut h = std::hash::DefaultHasher::new();
    (libs, dirs).hash(&mut h);
    for p in libs.iter().filter_map(|l| l.archive(dirs)) {
        if let Ok(m) = p.metadata() {
            (m.len(), m.modified().ok()).hash(&mut h);
        }
    }
    let dir = dir();
    let so = dir.join(format!("{:016x}.so", h.finish()));
    if !so.exists() {
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        // Written next to it, then renamed: two runs can cross each other.
        let new = dir.join(format!("{}.tmp", std::process::id()));
        let mut c = Command::new("cc");
        c.args(["-shared", "-o"]).arg(&new).args(dirs.iter().map(|d| format!("-L{d}")));
        // The whole archives: it is not known yet which symbols will be used. An object that appears in two
        // archives is kept only once.
        c.args(["-Wl,-z,lazy", "-Wl,--allow-multiple-definition", "-Wl,--no-as-needed", "-Wl,--whole-archive"]);
        c.args(libs.iter().filter_map(|l| l.archive(dirs)));
        c.arg("-Wl,--no-whole-archive").args(libs.iter().filter(|l| l.archive(dirs).is_none()).map(Lib::arg));
        // The program finds the shared libraries where they were at link time.
        c.args(dirs.iter().map(|d| format!("-Wl,-rpath,{d}")));
        let out = c.stdin(Stdio::null()).output().map_err(|e| format!("cc: {e}"))?;
        if !out.status.success() {
            let _ = std::fs::remove_file(&new);
            let e = String::from_utf8_lossy(&out.stderr).into_owned();
            bail!(
                "C libraries of the project: {}",
                e.lines().filter(|l| !l.trim().is_empty()).take(4).collect::<Vec<_>>().join("; ")
            );
        }
        std::fs::rename(&new, &so).map_err(|e| format!("{}: {e}", so.display()))?;
    }
    let path = CString::new(so.to_string_lossy().as_bytes()).map_err(|e| e.to_string())?;
    unsafe {
        let handle = libc::dlopen(path.as_ptr(), libc::RTLD_LAZY | libc::RTLD_GLOBAL);
        if handle.is_null() {
            let e = libc::dlerror();
            bail!(
                "C libraries of the project: {}",
                if e.is_null() { "cannot load".into() } else { CStr::from_ptr(e).to_string_lossy() }
            );
        }
        // The first field of `link_map` is the address where the object is loaded.
        let mut map: *const usize = std::ptr::null();
        if libc::dlinfo(handle, libc::RTLD_DI_LINKMAP, (&raw mut map).cast()) != 0 {
            return Ok(HashMap::new());
        }
        Ok(hidden(&std::fs::read(&so).unwrap_or_default())
            .unwrap_or_default()
            .into_iter()
            .map(|(n, a)| (n, a + *map))
            .collect())
    }
}
/// Hidden symbols of a 64-bit ELF object, and their position. The linker made them local: GNU ld puts them after a
/// file entry without a name, others leave them the "hidden" mark. The `static`s of C have neither the one nor
/// the other.
fn hidden(b: &[u8]) -> Option<Vec<(String, usize)>> {
    let int = |at: usize, n: usize| Some(b.get(at..at + n)?.iter().rev().fold(0usize, |a, x| a << 8 | *x as usize));
    let (table, size, count) = (int(0x28, 8)?, int(0x3a, 2)?, int(0x3c, 2)?);
    let head = |i: usize| -> Option<[usize; 4]> {
        let h = table + i * size;
        Some([int(h + 4, 4)?, int(h + 0x18, 8)?, int(h + 0x20, 8)?, int(h + 0x28, 4)?])
    };
    let [_, at, len, names] = (0..count).filter_map(head).find(|h| h[0] == 2)?;
    let names = head(names)?[1];
    let (mut v, mut globals) = (vec![], false);
    for s in (at..at + len).step_by(24) {
        let (name, info, other, section, value) =
            (int(s, 4)?, int(s + 4, 1)?, int(s + 5, 1)?, int(s + 6, 2)?, int(s + 8, 8)?);
        match info & 15 {
            4 => globals = name == 0,
            // Functions, data and assembler labels, in a section.
            0..=2 if name != 0 && section != 0 && section < 0xff00 && info >> 4 == 0 && (globals || other & 3 == 2) => {
                let n = b.get(names + name..)?;
                v.push((String::from_utf8_lossy(&n[..n.iter().position(|c| *c == 0)?]).into_owned(), value));
            }
            _ => {}
        }
    }
    Some(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn names_given_by_build_scripts() {
        let p = |s: &str| Lib::parse(s).map(|l| (l.name, l.fixed, l.verbatim));
        assert_eq!(p("z"), Some(("z".into(), false, false)));
        assert_eq!(p("static=sqlite3"), Some(("sqlite3".into(), true, false)));
        assert_eq!(p("static:+whole-archive,-bundle=a:b"), Some(("b".into(), true, false)));
        assert_eq!(p("static:+verbatim=x.lib"), Some(("x.lib".into(), true, true)));
        assert_eq!(p("framework=Cocoa"), None);
    }
}
