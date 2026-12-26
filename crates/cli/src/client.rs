//! The client: forwards the request, the terminal and the signals, then returns the exit code of the program.
use std::{
    io::Read,
    os::{
        fd::AsRawFd,
        unix::{net::UnixStream, process::CommandExt},
    },
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use anyhow::{Context, bail};
use kaochbuan::project::cache;

use crate::{
    Options,
    service::{socket, stamp},
    wire::{Program, Request, send, wait},
};

fn connect() -> anyhow::Result<UnixStream> {
    let path = socket();
    if let Ok(s) = UnixStream::connect(&path) {
        return Ok(s);
    }
    std::fs::create_dir_all(cache())?;
    let log = std::fs::OpenOptions::new().create(true).append(true).open(cache().join("service.log"))?;
    let end = Instant::now() + Duration::from_secs(10);
    let mut child = None;
    loop {
        // A service that is stopping still holds its lock for a moment: the new one then gives up, and we start over.
        if child.as_mut().is_none_or(|c: &mut std::process::Child| !matches!(c.try_wait(), Ok(None))) {
            let mut c = Command::new(std::env::current_exe()?);
            c.arg("service").current_dir("/").stdin(Stdio::null()).stdout(log.try_clone()?).stderr(log.try_clone()?);
            // Detached from the terminal: it outlives this client.
            unsafe {
                c.pre_exec(|| {
                    libc::setsid();
                    Ok(())
                });
            }
            child = Some(c.spawn().context("starting the service")?);
        }
        std::thread::sleep(Duration::from_millis(5));
        if let Ok(s) = UnixStream::connect(&path) {
            return Ok(s);
        }
        if Instant::now() > end {
            bail!("the service does not answer, see {}", cache().join("service.log").display());
        }
    }
}

pub fn run(o: &Options, args: &[String]) -> anyhow::Result<i32> {
    let program = Program {
        project: o.project.clone(),
        args: args.to_vec(),
        cwd: std::env::current_dir()?,
        env: std::env::vars_os().collect(),
    };
    let r = Request { verb: "run".into(), stamp: stamp(), program: Some(program) };
    loop {
        if let Some(code) = talk(&r, &[0, 1, 2]).inspect_err(|e| crate::explain(o, e))? {
            return Ok(code);
        }
    }
}
/// `list` and `stop`. Without a service, there is nothing to say.
pub fn ask(verb: &str) -> anyhow::Result<i32> {
    if UnixStream::connect(socket()).is_err() {
        eprintln!("[kaochbuan] no service");
        return Ok(0);
    }
    let r = Request { verb: verb.into(), stamp: stamp(), program: None };
    loop {
        if let Some(code) = talk(&r, &[])? {
            return Ok(code);
        }
    }
}

/// `None`: ask again.
fn talk(r: &Request, fds: &[i32]) -> anyhow::Result<Option<i32>> {
    let mut conn = connect()?;
    if send(&conn, &r.fields(), fds).is_err() {
        std::thread::sleep(Duration::from_millis(20));
        return Ok(None);
    }
    // Received as data, the signals meant for the program are forwarded to it.
    let signals = unsafe {
        let mut set: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        for s in [
            libc::SIGINT,
            libc::SIGTERM,
            libc::SIGHUP,
            libc::SIGQUIT,
            libc::SIGUSR1,
            libc::SIGUSR2,
            libc::SIGWINCH,
            libc::SIGTSTP,
            libc::SIGCONT,
        ] {
            libc::sigaddset(&mut set, s);
        }
        if !fds.is_empty() {
            libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
        }
        <std::os::fd::OwnedFd as std::os::fd::FromRawFd>::from_raw_fd(libc::signalfd(-1, &set, libc::SFD_CLOEXEC))
    };
    let (mut text, mut pid) = (Vec::new(), None::<i32>);
    loop {
        let ready = wait(&[conn.as_raw_fd(), signals.as_raw_fd()], None)?;
        if !fds.is_empty() && ready.contains(&signals.as_raw_fd()) {
            let mut i: libc::signalfd_siginfo = unsafe { std::mem::zeroed() };
            unsafe {
                libc::read(signals.as_raw_fd(), &raw mut i as *mut _, size_of_val(&i));
            }
            let s = i.ssi_signo as i32;
            match pid {
                Some(p) if s == libc::SIGTSTP => unsafe {
                    libc::kill(p, libc::SIGSTOP);
                    libc::raise(libc::SIGSTOP);
                    libc::kill(p, libc::SIGCONT);
                },
                Some(p) => unsafe {
                    libc::kill(p, s);
                },
                // No program yet: the client is what gets stopped.
                None if matches!(s, libc::SIGINT | libc::SIGTERM | libc::SIGHUP | libc::SIGQUIT) => {
                    return Ok(Some(128 + s));
                }
                None => {}
            }
        }
        if !ready.contains(&conn.as_raw_fd()) {
            continue;
        }
        let mut b = [0; 4096];
        let n = conn.read(&mut b).unwrap_or(0);
        if n == 0 {
            bail!("the base stopped, see {}", cache().join("service.log").display());
        }
        text.extend(&b[..n]);
        while let Some(i) = text.iter().position(|b| *b == b'\n') {
            let line =
                String::from_utf8_lossy(&text.drain(..=i).collect::<Vec<_>>()).trim_end().replace('\u{1f}', "\n");
            let (verb, rest) = line.split_once(' ').unwrap_or((&line, ""));
            match verb {
                "pid" => pid = rest.parse().ok(),
                "note" => {
                    if fds.is_empty() {
                        println!("{rest}");
                    } else {
                        eprintln!("[kaochbuan] {rest}");
                    }
                }
                "exit" => return Ok(Some(rest.parse().unwrap_or(1))),
                "signal" => unsafe {
                    // The shell must see the same end as the program's, without a second `core` file.
                    let s = rest.parse().unwrap_or(libc::SIGKILL);
                    libc::setrlimit(libc::RLIMIT_CORE, &libc::rlimit { rlim_cur: 0, rlim_max: 0 });
                    libc::signal(s, libc::SIG_DFL);
                    let mut set: libc::sigset_t = std::mem::zeroed();
                    libc::sigemptyset(&mut set);
                    libc::pthread_sigmask(libc::SIG_SETMASK, &set, std::ptr::null_mut());
                    libc::raise(s);
                    return Ok(Some(128 + s));
                },
                "again" => {
                    if !rest.is_empty() {
                        eprintln!("[kaochbuan] restarting: {rest}");
                    }
                    return Ok(None);
                }
                "stale" => {
                    std::thread::sleep(Duration::from_millis(20));
                    return Ok(None);
                }
                "error" => bail!("{rest}"),
                _ => {}
            }
        }
    }
}
