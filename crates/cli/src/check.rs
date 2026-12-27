//! `cargo check` beside the program: rustc remains the judge of code that kaochbuan runs without it.
//!
//! It is run by a separate process, which is not a child of the program: a program that waits for its children, or
//! handles `SIGCHLD`, must only see its own. The two are linked by a socket. Each byte sent asks for a check, each byte
//! received is a verdict, and the end of the program ends the check.
use std::{
    collections::HashSet,
    fmt::Write as _,
    io::{IsTerminal, Read, Write as _},
    os::{
        fd::{AsRawFd, FromRawFd, OwnedFd},
        unix::{net::UnixStream, process::CommandExt},
    },
    path::Path,
    process::{Child, Command, Stdio},
    sync::{
        OnceLock,
        atomic::{AtomicBool, Ordering::Relaxed},
        mpsc::{Receiver, RecvTimeoutError, Sender, channel},
    },
    time::{Duration, Instant},
};

use anyhow::bail;

use crate::Options;

/// Pause without modification before `cargo check`.
const PAUSE: Duration = Duration::from_millis(500);
/// Requests: check now, or after a pause because a source changed.
const NOW: u8 = b'n';
const CHANGED: u8 = b'c';
/// Verdicts.
const ACCEPTED: u8 = 1;
const REJECTED: u8 = 2;

/// The process that opened it, and the socket to the checker.
static LINK: OnceLock<(u32, UnixStream)> = OnceLock::new();

/// Starts the checker, and a first check. No effect with `--no-check`, or if it is already started.
pub fn start(o: &Options) {
    if !o.check || LINK.get().is_some() {
        return;
    }
    match open(o) {
        Ok(link) => {
            let _ = LINK.set((std::process::id(), link));
            ask(NOW);
            // The program can end by itself, from any of its threads.
            if !o.watch && !o.quiet {
                unsafe {
                    libc::atexit(unfinished);
                }
            }
        }
        Err(e) => eprintln!("[kaochbuan] cargo check: {e}"),
    }
}
fn open(o: &Options) -> std::io::Result<UnixStream> {
    let (link, theirs) = UnixStream::pair()?;
    let mut c = Command::new("/proc/self/exe");
    c.arg0("kaochbuan").arg("checker").arg(&o.project);
    for (on, option) in [(!o.watch, "once"), (o.quiet, "quiet"), (o.full_errors, "full")] {
        if on {
            c.arg(option);
        }
    }
    c.arg("--").args(&o.checked);
    // This child only starts the checker, and ends at once.
    c.stdin(Stdio::from(OwnedFd::from(theirs))).stdout(Stdio::null()).status()?;
    Ok(link)
}
fn ask(what: u8) {
    if let Some((_, link)) = LINK.get() {
        // The program may have given back its default effect to SIGPIPE.
        unsafe {
            libc::send(link.as_raw_fd(), (&raw const what).cast(), 1, libc::MSG_NOSIGNAL);
        }
    }
}
/// A source changed: cancels the check in progress, and asks for another.
pub fn changed() {
    ask(CHANGED);
}
/// The program cannot run: the errors of rustc say why better than we do. Waits for them.
pub fn explain(o: &Options) {
    start(o);
    if let Some((_, link)) = LINK.get() {
        if !o.quiet {
            eprintln!("[kaochbuan] this code cannot run; waiting for cargo check");
        }
        let _ = (&*link).read_exact(&mut [0]);
        KNOWN.store(true, Relaxed);
    }
}
/// Waits for the verdict of a single check: does rustc accept the code? `None` with `--no-check`.
pub fn verdict() -> Option<bool> {
    let (_, link) = LINK.get()?;
    let mut b = [0];
    (&*link).read_exact(&mut b).ok()?;
    KNOWN.store(true, Relaxed);
    Some(b[0] == ACCEPTED)
}
/// The verdict was read: nothing is missing at the end of the program.
static KNOWN: AtomicBool = AtomicBool::new(false);
/// Without this, the end of the program could be taken for a favorable verdict.
extern "C" fn unfinished() {
    let Some((pid, link)) = LINK.get().filter(|_| !KNOWN.load(Relaxed)) else { return };
    let mut b = 0u8;
    let n = unsafe { libc::recv(link.as_raw_fd(), (&raw mut b).cast(), 1, libc::MSG_PEEK | libc::MSG_DONTWAIT) };
    // Not in a child made by `fork`.
    if n < 0 && std::io::Error::last_os_error().kind() == std::io::ErrorKind::WouldBlock && *pid == std::process::id() {
        let _ = std::io::stderr().write_all(b"[kaochbuan] cargo check: not finished, the program ended first\n");
    }
}

enum Event {
    Asked(u8),
    /// The program ended.
    Gone,
    /// End of the check with this number: its two outputs.
    Done(u64, String, String),
}

/// The checker.
pub fn main(args: &[String]) -> anyhow::Result<()> {
    let Some((project, options)) = args.split_first() else { bail!("no project") };
    let (options, checked) = options.split_at(options.iter().position(|o| o == "--").unwrap_or(options.len()));
    let has = |o: &str| options.iter().any(|x| x == o);
    // The program is no longer our parent. No other thread is running yet.
    match unsafe { libc::fork() } {
        0 => {}
        -1 => return Err(std::io::Error::last_os_error().into()),
        _ => unsafe { libc::_exit(0) },
    }
    // The program and its reloads come first.
    unsafe {
        libc::nice(10);
    }
    let link = unsafe { UnixStream::from_raw_fd(0) };
    let (tx, events) = channel();
    let (mut requests, asked) = (link.try_clone()?, tx.clone());
    std::thread::spawn(move || {
        let mut b = [0];
        while requests.read_exact(&mut b).is_ok() {
            let _ = asked.send(Event::Asked(b[0]));
        }
        let _ = asked.send(Event::Gone);
    });
    let (mut due, mut running, mut number) = (None::<Instant>, None::<Child>, 0);
    loop {
        match next(&events, due) {
            Some(Event::Asked(what)) => {
                stop(&mut running);
                due = Some(Instant::now() + if what == NOW { Duration::ZERO } else { PAUSE });
            }
            Some(Event::Gone) => {
                stop(&mut running);
                return Ok(());
            }
            Some(Event::Done(n, out, err)) if n == number => {
                let Some(mut c) = running.take() else { continue };
                let ok = c.wait()?.success();
                let text = report(ok, &out, &err, has("quiet"));
                // All at once: the program writes there too.
                let _ = std::io::stderr().write_all(text.as_bytes());
                let _ = (&link).write_all(&[if ok { ACCEPTED } else { REJECTED }]);
                if has("once") {
                    return Ok(());
                }
            }
            // A cancelled check.
            Some(Event::Done(..)) => {}
            None => {
                due = None;
                number += 1;
                match cargo(project.as_ref(), has("full"), checked.get(1..).unwrap_or_default(), number, &tx) {
                    Ok(c) => running = Some(c),
                    Err(e) => {
                        eprintln!("[kaochbuan] cargo check: cannot start: {e}");
                        let _ = (&link).write_all(&[REJECTED]);
                    }
                }
            }
        }
    }
}
/// Next event, `None` once `due` is reached.
fn next(events: &Receiver<Event>, due: Option<Instant>) -> Option<Event> {
    let Some(due) = due else { return Some(events.recv().unwrap_or(Event::Gone)) };
    match events.recv_timeout(due.saturating_duration_since(Instant::now())) {
        Ok(e) => Some(e),
        Err(RecvTimeoutError::Timeout) => None,
        Err(RecvTimeoutError::Disconnected) => Some(Event::Gone),
    }
}
fn stop(running: &mut Option<Child>) {
    if let Some(mut c) = running.take() {
        let _ = c.kill();
        let _ = c.wait();
    }
}
fn cargo(project: &Path, full: bool, checked: &[String], number: u64, tx: &Sender<Event>) -> std::io::Result<Child> {
    let color = std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty());
    let format = match (full, color) {
        (true, false) => "json",
        (true, true) => "json-diagnostic-rendered-ansi",
        (false, false) => "json-diagnostic-short",
        (false, true) => "json-diagnostic-short,json-diagnostic-rendered-ansi",
    };
    let mut c = Command::new("cargo")
        .args(["check", "--quiet", "--message-format", format])
        .args(checked)
        .current_dir(project)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let (out, err, tx) = (c.stdout.take(), c.stderr.take(), tx.clone());
    std::thread::spawn(move || {
        let err = std::thread::spawn(move || read(err));
        let out = read(out);
        let _ = tx.send(Event::Done(number, out, err.join().unwrap_or_default()));
    });
    Ok(c)
}
fn read(from: Option<impl Read>) -> String {
    let mut b = vec![];
    if let Some(mut f) = from {
        let _ = f.read_to_end(&mut b);
    }
    String::from_utf8_lossy(&b).into_owned()
}

/// What rustc found, then one line that gives the verdict: `cargo check: ok`, or the number of errors.
fn report(ok: bool, out: &str, err: &str, quiet: bool) -> String {
    let (mut text, mut seen, mut errors, mut warnings) = (String::new(), HashSet::new(), 0, 0);
    for l in out.lines() {
        let Ok(m) = serde_json::from_str::<serde_json::Value>(l) else { continue };
        let m = &m["message"];
        let (Some(level), Some(what), Some(shown)) =
            (m["level"].as_str(), m["message"].as_str(), m["rendered"].as_str())
        else {
            continue;
        };
        // The count of each crate; and a file shared by two targets gives its messages twice.
        let count = what.starts_with("aborting due to")
            || what.ends_with("warning emitted")
            || what.ends_with("warnings emitted");
        if level == "failure-note" || count || !seen.insert(shown.to_owned()) {
            continue;
        }
        if level.starts_with("error") {
            errors += 1;
        } else if level == "warning" {
            warnings += 1;
        }
        text += shown;
        if !shown.ends_with('\n') {
            text.push('\n');
        }
    }
    let many = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    let more = if warnings == 0 { String::new() } else { format!(", {}", many(warnings, "warning")) };
    if !ok && errors == 0 {
        // A manifest, a dependency or a build script: cargo itself says what is wrong.
        text += err.trim_end();
        text += "\n[kaochbuan] cargo check: failed (see above); running this code may not work\n";
    } else if !ok {
        let errors = many(errors, "error");
        let _ = writeln!(text, "[kaochbuan] cargo check: {errors}{more} (see above); running this code may not work");
    } else if !quiet {
        let _ = writeln!(text, "[kaochbuan] cargo check: ok{more}");
    }
    text
}
