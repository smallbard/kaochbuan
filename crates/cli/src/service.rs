//! The service: a small process that receives the requests and hands them to the base of the project, starting it if
//! needed. It analyzes nothing itself.
use std::{
    collections::BTreeMap,
    io,
    os::{
        fd::{AsFd, AsRawFd, OwnedFd},
        unix::{
            fs::{MetadataExt, OpenOptionsExt},
            net::{UnixListener, UnixStream},
            process::CommandExt,
        },
    },
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::Duration,
};

use kaochbuan::project::{cache, digest};

use crate::wire::{Program, Request, receive, say, send, wait};

/// A base or a service that nobody uses any more stops after this delay.
pub fn idle() -> Duration {
    Duration::from_secs(std::env::var("KAO_IDLE").ok().and_then(|v| v.parse().ok()).unwrap_or(1800))
}

/// One service per user and per cache.
pub fn socket() -> PathBuf {
    let name = format!("kaochbuan-{:016x}.sock", digest(cache().as_os_str().as_encoded_bytes()));
    // A socket path is limited to about a hundred bytes.
    let dir = std::env::var_os("XDG_RUNTIME_DIR").map(PathBuf::from).filter(|p| p.is_dir()).unwrap_or_else(cache);
    dir.join(name)
}
/// Identity of the executable: a service left from a previous version must give way.
pub fn stamp() -> String {
    std::fs::metadata("/proc/self/exe")
        .map_or_default(|m| format!("{} {} {} {}", m.dev(), m.ino(), m.mtime(), m.mtime_nsec()))
}

/// Root of the repository, or of the project if there is none, and Git folder shared by all its worktrees.
pub fn tree(project: &Path) -> (PathBuf, PathBuf) {
    for top in project.ancestors() {
        let git = top.join(".git");
        if git.is_dir() {
            return (top.to_owned(), git);
        }
        let Ok(text) = std::fs::read_to_string(&git) else { continue };
        let Some(dir) = text.strip_prefix("gitdir:").map(|d| top.join(d.trim())) else { continue };
        let common = std::fs::read_to_string(dir.join("commondir")).map(|c| dir.join(c.trim())).unwrap_or(dir);
        return (top.to_owned(), common.canonicalize().unwrap_or(common));
    }
    (project.to_owned(), project.to_owned())
}

/// What the worktrees of a project share.
pub fn key(project: &Path) -> PathBuf {
    let (top, common) = tree(project);
    common.components().chain(project.strip_prefix(&top).unwrap_or(Path::new("")).components()).collect()
}

struct Base {
    child: Child,
    control: UnixStream,
}

pub fn main() -> anyhow::Result<()> {
    let path = socket();
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d)?;
    }
    // Held until the end of the process: never two services on the same socket.
    let lock = std::fs::OpenOptions::new().create(true).append(true).mode(0o600).open(path.with_extension("lock"))?;
    if unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
        return Ok(());
    }
    let _ = std::fs::remove_file(&path);
    unsafe {
        libc::umask(0o077);
    }
    let listener = UnixListener::bind(&path)?;
    let mine = stamp();
    let mut bases: BTreeMap<PathBuf, Base> = BTreeMap::new();
    loop {
        let fds: Vec<_> =
            std::iter::once(listener.as_raw_fd()).chain(bases.values().map(|b| b.control.as_raw_fd())).collect();
        let ready = wait(&fds, bases.is_empty().then(idle))?;
        if ready.is_empty() && bases.is_empty() {
            break;
        }
        // A base only speaks to withdraw: stopped, or outdated and kept by its own sessions only.
        let gone: Vec<_> =
            bases.iter().filter(|(_, b)| ready.contains(&b.control.as_raw_fd())).map(|(k, _)| k.clone()).collect();
        for k in gone {
            if let Some(b) = bases.remove(&k) {
                reap(b);
            }
        }
        if !ready.contains(&listener.as_raw_fd()) {
            continue;
        }
        let Ok((conn, _)) = listener.accept() else { continue };
        if !same_user(&conn) {
            continue;
        }
        let _ = conn.set_read_timeout(Some(Duration::from_secs(5)));
        let Ok(Some((fields, fds))) = receive(&conn) else { continue };
        let _ = conn.set_read_timeout(None);
        let r = Request::of(fields);
        if r.stamp != mine {
            say(&conn, "stale");
            break;
        }
        match (r.verb.as_str(), &r.program) {
            ("stop", _) => {
                say(&conn, "exit 0");
                break;
            }
            ("list", _) => {
                for (k, b) in &bases {
                    list(&conn, k, b);
                }
                say(&conn, "exit 0");
            }
            ("run", Some(p)) if fds.len() == 3 => {
                let key = key(&p.project);
                let all: Vec<_> = std::iter::once(conn.as_raw_fd()).chain(fds.iter().map(AsRawFd::as_raw_fd)).collect();
                // A base that stopped without warning is started again once.
                let mut left = 2;
                let done = loop {
                    left -= 1;
                    let sent = (|| {
                        if !bases.contains_key(&key) {
                            bases.insert(key.clone(), start(p)?);
                        }
                        send(&bases[&key].control, &r.fields(), &all)
                    })();
                    if sent.is_ok() || left == 0 {
                        break sent;
                    }
                    if let Some(b) = bases.remove(&key) {
                        reap(b);
                    }
                };
                if let Err(e) = done {
                    say(&conn, &format!("error project base: {e}"));
                }
            }
            _ => say(&conn, "error unknown request"),
        }
    }
    // Without a service, the bases end with their sessions.
    let _ = std::fs::remove_file(&path);
    Ok(())
}

fn same_user(s: &UnixStream) -> bool {
    let mut c = libc::ucred { pid: 0, uid: u32::MAX, gid: 0 };
    let mut n = size_of::<libc::ucred>() as libc::socklen_t;
    unsafe {
        libc::getsockopt(s.as_raw_fd(), libc::SOL_SOCKET, libc::SO_PEERCRED, &raw mut c as *mut _, &mut n) == 0
            && c.uid == libc::getuid()
    }
}
/// Waits for the end of a withdrawn base without blocking the service.
fn reap(mut b: Base) {
    drop(b.control);
    std::thread::spawn(move || b.child.wait());
}

/// Starts a base with the environment of the first request.
fn start(p: &Program) -> io::Result<Base> {
    let (control, theirs) = UnixStream::pair()?;
    let log = std::fs::OpenOptions::new().create(true).append(true).open(cache().join("service.log"))?;
    let mut c = Command::new("/proc/self/exe");
    c.arg0("kaochbuan")
        .arg("base")
        .env_clear()
        .envs(p.env.iter().map(|(k, v)| (k, v)))
        .current_dir("/")
        .process_group(0);
    let child =
        c.stdin(Stdio::from(OwnedFd::from(theirs))).stdout(log.as_fd().try_clone_to_owned()?).stderr(log).spawn()?;
    Ok(Base { child, control })
}
/// Private memory of a process, in MB.
pub fn private(pid: u32) -> u64 {
    let t = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")).unwrap_or_default();
    t.lines()
        .filter(|l| l.starts_with("Private_"))
        .filter_map(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok())
        .sum::<u64>()
        / 1024
}
/// Memory in use, shared or not, in MB.
pub fn rss(pid: u32) -> u64 {
    std::fs::read_to_string(format!("/proc/{pid}/status"))
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmRSS"))?.split_whitespace().nth(1)?.parse::<u64>().ok())
        .unwrap_or(0)
        / 1024
}
/// Processes started by this one, itself included: each target of `test --watch` has its own.
fn descendants(pid: u32) -> Vec<u32> {
    std::iter::once(pid).chain(children(pid).into_iter().flat_map(descendants)).collect()
}
fn children(pid: u32) -> Vec<u32> {
    let tasks = std::fs::read_dir(format!("/proc/{pid}/task")).into_iter().flatten().flatten();
    tasks
        .filter_map(|t| std::fs::read_to_string(t.path().join("children")).ok())
        .flat_map(|c| c.split_whitespace().filter_map(|p| p.parse().ok()).collect::<Vec<_>>())
        .collect()
}
fn list(conn: &UnixStream, key: &Path, b: &Base) {
    let pid = b.child.id();
    let rss = rss(pid);
    say(conn, &format!("note {}: base {pid}, {rss} MB", key.display()));
    for s in children(pid) {
        if std::fs::read_to_string(format!("/proc/{s}/comm")).is_ok_and(|c| c.starts_with("rust-analyzer")) {
            continue;
        }
        let dir = std::fs::read_link(format!("/proc/{s}/cwd")).unwrap_or_default();
        let memory: u64 = descendants(s).into_iter().map(private).sum();
        say(conn, &format!("note   program {s}, {memory} MB, in {}", dir.display()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn worktrees_share_a_key() {
        let d = std::env::temp_dir().join(format!("kao-tree-{}", std::process::id()));
        std::fs::create_dir_all(d.join("a/.git/worktrees/b")).unwrap();
        std::fs::create_dir_all(d.join("b/sub")).unwrap();
        std::fs::write(d.join("a/.git/worktrees/b/commondir"), "../..\n").unwrap();
        std::fs::write(d.join("b/.git"), format!("gitdir: {}\n", d.join("a/.git/worktrees/b").display())).unwrap();
        let d = d.canonicalize().unwrap();
        assert_eq!(tree(&d.join("b/sub")), (d.join("b"), d.join("a/.git")));
        assert_eq!(tree(&d.join("a")), (d.join("a"), d.join("a/.git")));
        std::fs::remove_dir_all(d).unwrap();
    }
}
