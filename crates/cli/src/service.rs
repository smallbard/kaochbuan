//! Le service : un petit processus qui reçoit les demandes et les confie à la base du projet, en la lançant au besoin.
//! Il n'analyse rien lui-même.
use std::{collections::BTreeMap, io, os::{fd::{AsFd, AsRawFd, OwnedFd}, unix::{ffi::OsStringExt, fs::{MetadataExt, OpenOptionsExt}, net::{UnixListener, UnixStream}, process::CommandExt}}, path::{Path, PathBuf}, process::{Child, Command, Stdio}, time::Duration};

use kaochbuan::project::{cache, digest};

use crate::wire::{receive, say, send, wait};

/// Une base ou un service qui ne sert plus à personne s'arrête après ce délai.
pub fn idle() -> Duration { Duration::from_secs(std::env::var("KAO_IDLE").ok().and_then(|v| v.parse().ok()).unwrap_or(1800)) }

/// Un service par utilisateur et par cache.
pub fn socket() -> PathBuf {
    let name = format!("kaochbuan-{:016x}.sock", digest(cache().as_os_str().as_encoded_bytes()));
    // Un chemin de socket est limité à une centaine d'octets.
    let dir = std::env::var_os("XDG_RUNTIME_DIR").map(PathBuf::from).filter(|p| p.is_dir()).unwrap_or_else(cache);
    dir.join(name)
}
/// Identité de l'exécutable : un service resté d'une version précédente doit laisser la place.
pub fn stamp() -> String { std::fs::metadata("/proc/self/exe").map(|m| format!("{} {} {} {}", m.dev(), m.ino(), m.mtime(), m.mtime_nsec())).unwrap_or_default() }

/// Racine du dépôt, ou à défaut du projet, et dossier Git commun à tous ses worktrees.
pub fn tree(project: &Path) -> (PathBuf, PathBuf) {
    for top in project.ancestors() {
        let git = top.join(".git");
        if git.is_dir() { return (top.to_owned(), git); }
        let Ok(text) = std::fs::read_to_string(&git) else { continue };
        let Some(dir) = text.strip_prefix("gitdir:").map(|d| top.join(d.trim())) else { continue };
        let common = std::fs::read_to_string(dir.join("commondir")).map(|c| dir.join(c.trim())).unwrap_or(dir);
        return (top.to_owned(), common.canonicalize().unwrap_or(common));
    }
    (project.to_owned(), project.to_owned())
}

/// Ce que partagent les worktrees d'un projet.
pub fn key(project: &Path) -> PathBuf {
    let (top, common) = tree(project);
    common.components().chain(project.strip_prefix(&top).unwrap_or(Path::new("")).components()).collect()
}

struct Base { child: Child, control: UnixStream }

pub fn main() -> anyhow::Result<()> {
    let path = socket();
    if let Some(d) = path.parent() { std::fs::create_dir_all(d)?; }
    // Tenu jusqu'à la fin du processus : jamais deux services sur le même socket.
    let lock = std::fs::OpenOptions::new().create(true).append(true).mode(0o600).open(path.with_extension("lock"))?;
    if unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 { return Ok(()); }
    let _ = std::fs::remove_file(&path);
    unsafe { libc::umask(0o077); }
    let listener = UnixListener::bind(&path)?;
    let mine = stamp();
    let mut bases: BTreeMap<PathBuf, Base> = BTreeMap::new();
    loop {
        let fds: Vec<_> = std::iter::once(listener.as_raw_fd()).chain(bases.values().map(|b| b.control.as_raw_fd())).collect();
        let ready = wait(&fds, bases.is_empty().then(idle));
        if ready.is_empty() && bases.is_empty() { break; }
        // Une base ne parle que pour se retirer : arrêtée, ou périmée et gardée par ses seules sessions.
        let gone: Vec<_> = bases.iter().filter(|(_, b)| ready.contains(&b.control.as_raw_fd())).map(|(k, _)| k.clone()).collect();
        for k in gone { if let Some(b) = bases.remove(&k) { reap(b); } }
        if !ready.contains(&listener.as_raw_fd()) { continue; }
        let Ok((conn, _)) = listener.accept() else { continue };
        if !same_user(&conn) { continue; }
        let _ = conn.set_read_timeout(Some(Duration::from_secs(5)));
        let Ok(Some((fields, fds))) = receive(&conn) else { continue };
        let _ = conn.set_read_timeout(None);
        let text = |i: usize| fields.get(i).map(|f| String::from_utf8_lossy(f).into_owned()).unwrap_or_default();
        if text(1) != mine { say(&conn, "stale"); break; }
        match text(0).as_str() {
            "stop" => { say(&conn, "exit 0"); break; }
            "list" => { for (k, b) in &bases { list(&conn, k, b); } say(&conn, "exit 0"); }
            "run" if fields.len() >= 4 && fds.len() == 3 => {
                let project = PathBuf::from(std::ffi::OsString::from_vec(fields[2].clone()));
                let key = key(&project);
                let all: Vec<_> = std::iter::once(conn.as_raw_fd()).chain(fds.iter().map(AsRawFd::as_raw_fd)).collect();
                // Une base arrêtée sans prévenir est relancée une fois.
                let mut left = 2;
                let r = loop {
                    left -= 1;
                    let r = (|| {
                        if !bases.contains_key(&key) { bases.insert(key.clone(), start(&fields)?); }
                        send(&bases[&key].control, &fields, &all)
                    })();
                    if r.is_ok() || left == 0 { break r; }
                    if let Some(b) = bases.remove(&key) { reap(b); }
                };
                if let Err(e) = r { say(&conn, &format!("error base du projet : {e}")); }
            }
            _ => say(&conn, "error demande inconnue"),
        }
    }
    // Sans service, les bases finissent avec leurs sessions.
    let _ = std::fs::remove_file(&path);
    Ok(())
}

fn same_user(s: &UnixStream) -> bool {
    let mut c = libc::ucred { pid: 0, uid: u32::MAX, gid: 0 };
    let mut n = size_of::<libc::ucred>() as libc::socklen_t;
    unsafe { libc::getsockopt(s.as_raw_fd(), libc::SOL_SOCKET, libc::SO_PEERCRED, &raw mut c as *mut _, &mut n) == 0 && c.uid == libc::getuid() }
}
/// Attend la fin d'une base retirée sans bloquer le service.
fn reap(mut b: Base) { drop(b.control); std::thread::spawn(move || b.child.wait()); }

/// Lance une base avec l'environnement de la première demande.
fn start(fields: &[Vec<u8>]) -> io::Result<Base> {
    let (control, theirs) = UnixStream::pair()?;
    let log = std::fs::OpenOptions::new().create(true).append(true).open(cache().join("service.log"))?;
    let mut c = Command::new("/proc/self/exe");
    c.arg0("kaochbuan").arg("base").env_clear().envs(env_of(fields)).current_dir("/").process_group(0);
    let child = c.stdin(Stdio::from(OwnedFd::from(theirs))).stdout(log.as_fd().try_clone_to_owned()?).stderr(log).spawn()?;
    Ok(Base { child, control })
}
/// Champs d'un `run` : verbe, version, projet, nombre d'arguments, arguments, puis l'environnement.
pub fn env_of(fields: &[Vec<u8>]) -> Vec<(std::ffi::OsString, std::ffi::OsString)> {
    let n: usize = std::str::from_utf8(&fields[3]).ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    fields.iter().skip(4 + n + 1).filter_map(|f| { let i = f.iter().position(|b| *b == b'=')?; Some((OsStringExt::from_vec(f[..i].to_vec()), OsStringExt::from_vec(f[i + 1..].to_vec()))) }).collect()
}

/// Mémoire propre à un processus, en Mo.
pub fn private(pid: u32) -> u64 {
    let t = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")).unwrap_or_default();
    t.lines().filter(|l| l.starts_with("Private_")).filter_map(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok()).sum::<u64>() / 1024
}
/// Mémoire occupée, partagée ou non, en Mo.
pub fn rss(pid: u32) -> u64 { std::fs::read_to_string(format!("/proc/{pid}/status")).ok().and_then(|s| s.lines().find(|l| l.starts_with("VmRSS"))?.split_whitespace().nth(1)?.parse::<u64>().ok()).unwrap_or(0) / 1024 }
fn list(conn: &UnixStream, key: &Path, b: &Base) {
    let pid = b.child.id();
    let rss = rss(pid);
    say(conn, &format!("note {} : base {pid}, {rss} Mo", key.display()));
    let tasks = std::fs::read_dir(format!("/proc/{pid}/task")).into_iter().flatten().flatten();
    for s in tasks.filter_map(|t| std::fs::read_to_string(t.path().join("children")).ok()).flat_map(|c| c.split_whitespace().filter_map(|p| p.parse::<u32>().ok()).collect::<Vec<_>>()) {
        if std::fs::read_to_string(format!("/proc/{s}/comm")).is_ok_and(|c| c.starts_with("rust-analyzer")) { continue; }
        let dir = std::fs::read_link(format!("/proc/{s}/cwd")).unwrap_or_default();
        say(conn, &format!("note   programme {s}, {} Mo, dans {}", private(s), dir.display()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn worktrees_share_a_key() {
        let d = std::env::temp_dir().join(format!("kao-tree-{}", std::process::id()));
        std::fs::create_dir_all(d.join("a/.git/worktrees/b")).unwrap();
        std::fs::create_dir_all(d.join("b/sous")).unwrap();
        std::fs::write(d.join("a/.git/worktrees/b/commondir"), "../..\n").unwrap();
        std::fs::write(d.join("b/.git"), format!("gitdir: {}\n", d.join("a/.git/worktrees/b").display())).unwrap();
        let d = d.canonicalize().unwrap();
        assert_eq!(tree(&d.join("b/sous")), (d.join("b"), d.join("a/.git")));
        assert_eq!(tree(&d.join("a")), (d.join("a"), d.join("a/.git")));
        std::fs::remove_dir_all(d).unwrap();
    }
}
