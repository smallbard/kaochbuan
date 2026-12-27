//! Signals of the program. A signal arrives at any time, even during a translation: the machine cannot
//! run the handler on the spot. Ours writes the signal to a pipe, and a separate thread calls that of the
//! program. Difference with native: `raise` can return before the handler has finished.
use std::{
    mem::{size_of, zeroed},
    ptr::null_mut,
    sync::{
        Mutex, MutexGuard,
        atomic::{AtomicI32, Ordering::SeqCst},
    },
};

use libc::{SIG_DFL, SIG_ERR, SIG_IGN, c_int, c_void, siginfo_t};

#[repr(C)]
struct Note {
    signal: c_int,
    info: siginfo_t,
}

/// Input of the pipe.
static PIPE: AtomicI32 = AtomicI32::new(-1);
/// Process that reads the pipe: a child created by `fork` does not have this thread.
static OWNER: AtomicI32 = AtomicI32::new(0);
/// What the program asked for, by signal.
static ASKED: Mutex<Asked> = Mutex::new([None; 65]);

/// Last stop signal forwarded to the program.
static STOP: AtomicI32 = AtomicI32::new(0);

extern "C" fn note(signal: c_int, info: *mut siginfo_t, _: *mut c_void) {
    unsafe {
        let e = *libc::__errno_location();
        if libc::getpid() == OWNER.load(SeqCst) {
            // Less than PIPE_BUF bytes: the write is not split.
            let n = Note { signal, info: *info };
            libc::write(PIPE.load(SeqCst), (&raw const n).cast(), size_of::<Note>());
        }
        *libc::__errno_location() = e;
    }
}
fn deliver(from: c_int) {
    unsafe {
        let mut n: Note = zeroed();
        loop {
            let r = libc::read(from, (&raw mut n).cast(), size_of::<Note>());
            if r < 0 && *libc::__errno_location() == libc::EINTR {
                continue;
            }
            if r != size_of::<Note>() as isize {
                return;
            }
            let Some(a) = asked()[n.signal as usize].filter(handled) else { continue };
            if matches!(n.signal, libc::SIGHUP | libc::SIGINT | libc::SIGQUIT | libc::SIGTERM) {
                STOP.store(n.signal, SeqCst);
            }
            // Callback address: the machine prepares a state for this thread there.
            std::mem::transmute::<usize, extern "C" fn(c_int, *mut siginfo_t, *mut c_void)>(a.sa_sigaction)(
                n.signal,
                &mut n.info,
                null_mut(),
            );
            crate::runtime::sync::report(false);
        }
    }
}
/// Starts the pipe and its thread, once per process. The caller holds `ASKED`.
fn ready() -> bool {
    let me = unsafe { libc::getpid() };
    if OWNER.load(SeqCst) != me {
        let inherited = PIPE.load(SeqCst);
        let mut p = [0; 2];
        if unsafe { libc::pipe2(p.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
            return false;
        }
        // The write must never block the interrupted thread.
        unsafe { libc::fcntl(p[1], libc::F_SETFL, libc::O_NONBLOCK) };
        // No signal for this thread: it must not interrupt itself.
        let mut old = unsafe { zeroed() };
        unsafe {
            let mut all = zeroed();
            libc::sigfillset(&mut all);
            libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut old);
        }
        let made =
            std::thread::Builder::new().name("signals".into()).stack_size(256 << 20).spawn(move || deliver(p[0]));
        unsafe { libc::pthread_sigmask(libc::SIG_SETMASK, &old, null_mut()) };
        if made.is_err() {
            unsafe {
                libc::close(p[0]);
                libc::close(p[1]);
            }
            return false;
        }
        // The pipe first: from the moment `OWNER` is this process, the handler writes to it.
        PIPE.store(p[1], SeqCst);
        OWNER.store(me, SeqCst);
        // That of the parent, which would otherwise also receive the signals of this process.
        if inherited >= 0 {
            unsafe {
                libc::close(inherited);
            }
        }
    }
    true
}

type Asked = [Option<libc::sigaction>; 65];
fn asked() -> MutexGuard<'static, Asked> {
    ASKED.lock().unwrap_or_else(|e| e.into_inner())
}
fn handled(a: &libc::sigaction) -> bool {
    !matches!(a.sa_sigaction, SIG_DFL | SIG_IGN)
}

/// Held during a `fork`, so that the child finds the table in one piece. If the program has handlers, the signals wait
/// until the end: the child must first start again the thread that calls them, which it has lost.
pub struct Forking {
    asked: MutexGuard<'static, Asked>,
    mask: Option<libc::sigset_t>,
}
pub fn before_fork() -> Forking {
    let asked = asked();
    let mask = asked.iter().flatten().any(handled).then(|| unsafe {
        let (mut all, mut old) = (zeroed(), zeroed());
        libc::sigfillset(&mut all);
        libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut old);
        old
    });
    Forking { asked, mask }
}
pub fn after_fork(f: Forking, child: bool) {
    if child && f.mask.is_some() {
        ready();
    }
    drop(f.asked);
    if let Some(m) = f.mask {
        unsafe {
            libc::pthread_sigmask(libc::SIG_SETMASK, &m, null_mut());
        }
    }
}

/// The program is finished: its handlers must no longer be used. Returns the stop signal it received.
pub fn finish() -> Option<c_int> {
    let mut asked = asked();
    for (s, a) in asked.iter_mut().enumerate() {
        if a.take().is_some_and(|a| handled(&a)) {
            unsafe {
                libc::signal(s as c_int, SIG_DFL);
            }
        }
    }
    Some(STOP.swap(0, SeqCst)).filter(|s| *s != 0)
}

/// `sigaction` of the program.
///
/// # Safety
/// Same conditions as `libc::sigaction`.
pub unsafe fn action(signal: c_int, new: *const libc::sigaction, old: *mut libc::sigaction) -> c_int {
    unsafe {
        // Memory and instruction faults remain those of the machine: a handler already in place is announced.
        if matches!(signal, libc::SIGSEGV | libc::SIGBUS | libc::SIGILL | libc::SIGFPE) {
            if !old.is_null() {
                *old = zeroed();
                (*old).sa_sigaction = SIG_IGN;
            }
            return 0;
        }
        let (mut real, mut was): (libc::sigaction, libc::sigaction) = (zeroed(), zeroed());
        let own = !new.is_null() && handled(&*new);
        // Noted before being installed, so that an immediate signal finds its handler.
        let mut asked = asked();
        if own && !ready() {
            *libc::__errno_location() = libc::EAGAIN;
            return -1;
        }
        if !new.is_null() {
            real = *new;
            if own {
                real.sa_sigaction = note as *const () as usize;
                real.sa_flags |= libc::SA_SIGINFO;
            }
        }
        let r = libc::sigaction(signal, if new.is_null() { new } else { &real }, &mut was);
        if r != 0 {
            return r;
        }
        let slot = &mut asked[signal as usize];
        if !old.is_null() {
            *old = match *slot {
                Some(a) if was.sa_sigaction == note as *const () as usize => a,
                _ => was,
            };
        }
        if !new.is_null() {
            *slot = Some(*new);
        }
        0
    }
}
/// `signal` of the program.
///
/// # Safety
/// Same conditions as `libc::signal`.
pub unsafe fn simple(signal: c_int, handler: usize) -> usize {
    unsafe {
        let (mut new, mut old): (libc::sigaction, libc::sigaction) = (zeroed(), zeroed());
        new.sa_sigaction = handler;
        new.sa_flags = libc::SA_RESTART;
        if action(signal, &new, &mut old) != 0 { SIG_ERR } else { old.sa_sigaction }
    }
}
