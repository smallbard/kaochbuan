//! Le client : transmet la demande, le terminal et les signaux, puis rend le code de sortie du programme.
use std::{io::Read, os::{fd::AsRawFd, unix::{ffi::OsStrExt, net::UnixStream, process::CommandExt}}, process::{Command, Stdio}, time::{Duration, Instant}};

use anyhow::{Context, bail};
use kaochbuan::project::cache;

use crate::{Options, service::{socket, stamp}, wire::{send, wait}};

fn connect() -> anyhow::Result<UnixStream> {
    let path = socket();
    if let Ok(s) = UnixStream::connect(&path) { return Ok(s); }
    std::fs::create_dir_all(cache())?;
    let log = std::fs::OpenOptions::new().create(true).append(true).open(cache().join("service.log"))?;
    let end = Instant::now() + Duration::from_secs(10);
    let mut child = None;
    loop {
        // Un service qui s'arrête tient encore son verrou un instant : le nouveau renonce alors, et on recommence.
        if child.as_mut().is_none_or(|c: &mut std::process::Child| !matches!(c.try_wait(), Ok(None))) {
            let mut c = Command::new(std::env::current_exe()?);
            c.arg("service").current_dir("/").stdin(Stdio::null()).stdout(log.try_clone()?).stderr(log.try_clone()?);
            // Détaché du terminal : il survit à ce client.
            unsafe { c.pre_exec(|| { libc::setsid(); Ok(()) }); }
            child = Some(c.spawn().context("lancement du service")?);
        }
        std::thread::sleep(Duration::from_millis(5));
        if let Ok(s) = UnixStream::connect(&path) { return Ok(s); }
        if Instant::now() > end { bail!("le service ne répond pas, voir {}", cache().join("service.log").display()); }
    }
}

pub fn run(o: &Options, args: &[String]) -> anyhow::Result<i32> {
    use std::os::unix::ffi::OsStringExt;
    let mut f = vec![b"run".to_vec(), stamp().into(), o.project.as_os_str().as_bytes().to_vec(), args.len().to_string().into()];
    f.extend(args.iter().map(|a| a.clone().into_bytes()));
    f.push(std::env::current_dir()?.into_os_string().into_vec());
    f.extend(std::env::vars_os().map(|(k, v)| [k.as_bytes(), b"=", v.as_bytes()].concat()));
    loop { if let Some(code) = talk(&f, &[0, 1, 2])? { return Ok(code); } }
}
/// `list` et `stop`. Sans service, il n'y a rien à dire.
pub fn ask(verb: &str) -> anyhow::Result<i32> {
    if UnixStream::connect(socket()).is_err() { eprintln!("[kaochbuan] aucun service"); return Ok(0); }
    loop { if let Some(code) = talk(&[verb.into(), stamp().into()], &[])? { return Ok(code); } }
}

/// `None` : à redemander.
fn talk(fields: &[Vec<u8>], fds: &[i32]) -> anyhow::Result<Option<i32>> {
    let mut conn = connect()?;
    if send(&conn, fields, fds).is_err() { std::thread::sleep(Duration::from_millis(20)); return Ok(None); }
    // Reçus comme des données, les signaux destinés au programme lui sont transmis.
    let signals = unsafe {
        let mut set: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        for s in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT, libc::SIGUSR1, libc::SIGUSR2, libc::SIGWINCH, libc::SIGTSTP, libc::SIGCONT] { libc::sigaddset(&mut set, s); }
        if !fds.is_empty() { libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut()); }
        <std::os::fd::OwnedFd as std::os::fd::FromRawFd>::from_raw_fd(libc::signalfd(-1, &set, libc::SFD_CLOEXEC))
    };
    let (mut text, mut pid) = (Vec::new(), None::<i32>);
    loop {
        let ready = wait(&[conn.as_raw_fd(), signals.as_raw_fd()], None);
        if !fds.is_empty() && ready.contains(&signals.as_raw_fd()) {
            let mut i: libc::signalfd_siginfo = unsafe { std::mem::zeroed() };
            unsafe { libc::read(signals.as_raw_fd(), &raw mut i as *mut _, size_of_val(&i)); }
            let s = i.ssi_signo as i32;
            match pid {
                Some(p) if s == libc::SIGTSTP => unsafe { libc::kill(p, libc::SIGSTOP); libc::raise(libc::SIGSTOP); libc::kill(p, libc::SIGCONT); },
                Some(p) => unsafe { libc::kill(p, s); },
                // Pas encore de programme : c'est le client que l'on arrête.
                None if matches!(s, libc::SIGINT | libc::SIGTERM | libc::SIGHUP | libc::SIGQUIT) => return Ok(Some(128 + s)),
                None => {}
            }
        }
        if !ready.contains(&conn.as_raw_fd()) { continue; }
        let mut b = [0; 4096];
        let n = conn.read(&mut b).unwrap_or(0);
        if n == 0 { bail!("la base s'est arrêtée, voir {}", cache().join("service.log").display()); }
        text.extend(&b[..n]);
        while let Some(i) = text.iter().position(|b| *b == b'\n') {
            let line = String::from_utf8_lossy(&text.drain(..=i).collect::<Vec<_>>()).trim_end().replace('\u{1f}', "\n");
            let (verb, rest) = line.split_once(' ').unwrap_or((&line, ""));
            match verb {
                "pid" => pid = rest.parse().ok(),
                "note" => if fds.is_empty() { println!("{rest}") } else { eprintln!("[kaochbuan] {rest}") },
                "exit" => return Ok(Some(rest.parse().unwrap_or(1))),
                "signal" => unsafe {
                    // Le shell doit voir la même fin que celle du programme, sans second fichier `core`.
                    let s = rest.parse().unwrap_or(libc::SIGKILL);
                    libc::setrlimit(libc::RLIMIT_CORE, &libc::rlimit { rlim_cur: 0, rlim_max: 0 });
                    libc::signal(s, libc::SIG_DFL);
                    let mut set: libc::sigset_t = std::mem::zeroed();
                    libc::sigemptyset(&mut set);
                    libc::pthread_sigmask(libc::SIG_SETMASK, &set, std::ptr::null_mut());
                    libc::raise(s);
                    return Ok(Some(128 + s));
                },
                "again" => { if !rest.is_empty() { eprintln!("[kaochbuan] redémarrage : {rest}"); } return Ok(None); }
                "stale" => { std::thread::sleep(Duration::from_millis(20)); return Ok(None); }
                "error" => bail!("{rest}"),
                _ => {}
            }
        }
    }
}
