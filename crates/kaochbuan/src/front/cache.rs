//! What all projects share on the disk, and how several programs use it at the same time.
use std::{
    collections::HashSet,
    path::{Path, PathBuf},
};

use hir_expand::{digest, real};

/// What all projects share on the disk: `KAO_CACHE`, or `~/.cache/kaochbuan`.
pub fn cache() -> PathBuf {
    let var = |n: &str| std::env::var_os(n).filter(|v| !v.is_empty()).map(PathBuf::from);
    var("KAO_CACHE")
        .or_else(|| Some(var("XDG_CACHE_HOME").or_else(|| Some(var("HOME")?.join(".cache")))?.join("kaochbuan")))
        .unwrap_or_else(|| std::env::temp_dir().join("kaochbuan"))
}
/// Build scripts and macros compiled for us. Shared by all projects: a dependency is compiled there
/// only once, and keeps the same `OUT_DIR` from one worktree to another.
pub fn cargo_dir() -> PathBuf {
    cache().join("cargo")
}
/// Settings of every call of cargo in this folder: with others, it would build everything again beside. The symbols of the
/// build scripts and of the macros would take two thirds of the space.
pub fn cargo_env() -> Option<(&'static str, &'static str)> {
    const STRIP: &str = "CARGO_PROFILE_DEV_BUILD_OVERRIDE_STRIP";
    std::env::var_os(STRIP).is_none().then_some((STRIP, "true"))
}
fn users() -> std::io::Result<std::fs::File> {
    std::fs::create_dir_all(cache())?;
    std::fs::File::create(cache().join("use.lock"))
}
/// Keeps the content of the cache until the end of this process, and of those that it creates by `fork`.
fn hold() -> std::io::Result<()> {
    static HELD: std::sync::Mutex<Option<std::fs::File>> = std::sync::Mutex::new(None);
    let mut held = HELD.lock().unwrap_or_else(|e| e.into_inner());
    if held.is_none() {
        let f = users()?;
        f.lock_shared()?;
        *held = Some(f);
    }
    Ok(())
}
/// The cache for oneself, as long as the file is open. `None`: a program uses it.
pub fn exclusive() -> std::io::Result<Option<std::fs::File>> {
    let f = users()?;
    match f.try_lock() {
        Ok(()) => Ok(Some(f)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(None),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
    }
}
/// Exclusive use of the common folder of cargo, on behalf of a worktree.
///
/// Cargo gives the same place there to the packages of all the worktrees of a project, and only compares dates: files
/// older than the last build pass for already built, even if it was for another worktree. What was built from something
/// else is therefore first declared to be redone.
pub struct Turn {
    _lock: std::fs::File,
    workspace: String,
    packages: Vec<(PathBuf, String)>,
}
/// Root of the last project opened, name and folder of its local packages.
static LOCAL: std::sync::Mutex<(PathBuf, Vec<(String, PathBuf)>)> = std::sync::Mutex::new((PathBuf::new(), vec![]));
/// Names the project that the next turns are for.
pub fn set_local(workspace: PathBuf, packages: Vec<(String, PathBuf)>) {
    *LOCAL.lock().unwrap_or_else(|e| e.into_inner()) = (workspace, packages);
}
impl Turn {
    pub fn take() -> std::io::Result<Turn> {
        hold()?;
        let lock = std::fs::File::create(cache().join("scripts.lock"))?;
        lock.lock()?;
        let local = LOCAL.lock().unwrap_or_else(|e| e.into_inner());
        let packages = local
            .1
            .iter()
            .map(|(name, dir)| {
                (cargo_dir().join("debug/build").join(name), format!("{:016x}", package_digest(&real(dir))))
            })
            .collect();
        let t = Turn { _lock: lock, workspace: real(&local.0).display().to_string(), packages };
        drop(local);
        for (u, _) in t.foreign() {
            match std::fs::remove_dir_all(u.join("fingerprint")) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
                _ => {}
            }
        }
        Ok(t)
    }
    /// What is built of these packages without carrying our mark, and this mark. A script can read anything in the
    /// worktree; a compiled crate only depends on its package, and on others that cargo follows.
    fn foreign(&self) -> Vec<(PathBuf, &str)> {
        let units = self.packages.iter().flat_map(|(d, content)| {
            std::fs::read_dir(d).into_iter().flatten().flatten().map(move |e| (e.path(), content))
        });
        units
            .map(|(u, content)| {
                let script = u.join("run").exists();
                (u, if script { &*self.workspace } else { content })
            })
            .filter(|(u, mark)| !std::fs::read_to_string(u.join("kaochbuan")).is_ok_and(|m| m == *mark))
            .collect()
    }
    /// To be called once cargo is done: what it built since is ours.
    pub fn done(&self) {
        for (u, m) in self.foreign() {
            if u.join("fingerprint").exists() {
                let _ = std::fs::write(u.join("kaochbuan"), m);
            }
        }
    }
}
/// Digest of the files of a package, without those of the packages it contains.
fn package_digest(dir: &Path) -> u64 {
    fn walk(dir: &Path, top: &Path, all: &mut Vec<(PathBuf, u64)>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let p = e.path();
            if e.file_name().to_string_lossy().starts_with('.') || e.file_name() == "target" || p == cache() {
                continue;
            }
            if p.is_dir() {
                if !p.join("Cargo.toml").exists() {
                    walk(&p, top, all);
                }
            } else if let Ok(b) = std::fs::read(&p) {
                all.push((p.strip_prefix(top).expect("inside").to_owned(), digest(&b)));
            }
        }
    }
    let mut all = vec![];
    walk(dir, dir, &mut all);
    all.sort();
    digest(format!("{all:?}").as_bytes())
}
/// Copies the outputs of the build scripts of this worktree. Cargo gives the same folder to all the worktrees of a
/// project: without this, another one would replace the generated code of a running program.
pub fn keep_outputs(workspace: &Path, dirs: impl Iterator<Item = PathBuf>) -> std::io::Result<()> {
    fn files(dir: &Path, base: &Path, out: &mut HashSet<PathBuf>) -> std::io::Result<()> {
        for e in std::fs::read_dir(dir)? {
            let p = e?.path();
            if p.is_dir() {
                files(&p, base, out)?;
            } else if p.is_file() {
                out.insert(p.strip_prefix(base).expect("inside").to_owned());
            }
        }
        Ok(())
    }
    let mine = cache().join("out").join(format!("{:016x}", digest(workspace.as_os_str().as_encoded_bytes())));
    let mut all = vec![];
    for from in dirs {
        let to = mine.join(from.strip_prefix(cargo_dir()).expect("in the common folder"));
        std::fs::create_dir_all(&to)?;
        let (mut new, mut old) = (HashSet::new(), HashSet::new());
        files(&from, &from, &mut new)?;
        files(&to, &to, &mut old)?;
        for f in old.difference(&new) {
            std::fs::remove_file(to.join(f))?;
        }
        for f in &new {
            let (text, to) = (std::fs::read(from.join(f))?, to.join(f));
            if std::fs::read(&to).is_ok_and(|t| t == text) {
                continue;
            }
            std::fs::create_dir_all(to.parent().expect("inside"))?;
            // Written next to it, then renamed: a program of this worktree can be reading it.
            let part = to.with_extension(format!("{}.part", std::process::id()));
            std::fs::write(&part, text)?;
            std::fs::rename(&part, &to)?;
        }
        all.push((from, to));
    }
    *hir_expand::OUTPUTS.write().unwrap_or_else(|e| e.into_inner()) = all;
    Ok(())
}
