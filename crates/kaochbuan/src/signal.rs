//! Signaux du programme. Un signal arrive n'importe quand, même pendant une traduction : la machine ne peut pas
//! exécuter le gestionnaire sur place. Le nôtre écrit le signal dans un tube, et un thread à part appelle celui du
//! programme. Différence avec le natif : `raise` peut revenir avant que le gestionnaire ait fini.
use std::{mem::{size_of, zeroed}, ptr::null_mut, sync::{Mutex, Once, atomic::{AtomicI32, Ordering::SeqCst}}};

use libc::{SIG_DFL, SIG_ERR, SIG_IGN, c_int, c_void, siginfo_t};

#[repr(C)]
struct Note { signal: c_int, info: siginfo_t }

/// Entrée du tube.
static PIPE: AtomicI32 = AtomicI32::new(-1);
/// Processus qui lit le tube : un enfant créé par `fork` n'a pas ce thread.
static OWNER: AtomicI32 = AtomicI32::new(0);
/// Ce que le programme a demandé, par signal.
static ASKED: Mutex<[Option<libc::sigaction>; 65]> = Mutex::new([None; 65]);

/// Dernier signal d'arrêt transmis au programme.
static STOP: AtomicI32 = AtomicI32::new(0);

extern "C" fn note(signal: c_int, info: *mut siginfo_t, _: *mut c_void) {
    unsafe {
        let e = *libc::__errno_location();
        if libc::getpid() == OWNER.load(SeqCst) {
            // Moins de PIPE_BUF octets : l'écriture ne se coupe pas.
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
            if r < 0 && *libc::__errno_location() == libc::EINTR { continue; }
            if r != size_of::<Note>() as isize { return; }
            let Some(a) = ASKED.lock().unwrap_or_else(|e| e.into_inner())[n.signal as usize] else { continue };
            if matches!(a.sa_sigaction, SIG_DFL | SIG_IGN) { continue; }
            if matches!(n.signal, libc::SIGHUP | libc::SIGINT | libc::SIGQUIT | libc::SIGTERM) { STOP.store(n.signal, SeqCst); }
            // Adresse de rappel : la machine s'y prépare un état pour ce thread.
            std::mem::transmute::<usize, extern "C" fn(c_int, *mut siginfo_t, *mut c_void)>(a.sa_sigaction)(n.signal, &mut n.info, null_mut());
            crate::sync::report(false);
        }
    }
}
fn ready() -> bool {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let mut p = [0; 2];
        if unsafe { libc::pipe2(p.as_mut_ptr(), libc::O_CLOEXEC) } != 0 { return; }
        // L'écriture ne doit jamais bloquer le thread interrompu.
        unsafe { libc::fcntl(p[1], libc::F_SETFL, libc::O_NONBLOCK) };
        // Aucun signal pour ce thread : il ne doit pas s'interrompre lui-même.
        let mut old = unsafe { zeroed() };
        unsafe { let mut all = zeroed(); libc::sigfillset(&mut all); libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut old); }
        let made = std::thread::Builder::new().name("signaux".into()).stack_size(256 << 20).spawn(move || deliver(p[0]));
        unsafe { libc::pthread_sigmask(libc::SIG_SETMASK, &old, null_mut()) };
        if made.is_ok() { OWNER.store(unsafe { libc::getpid() }, SeqCst); PIPE.store(p[1], SeqCst); }
    });
    PIPE.load(SeqCst) >= 0
}

/// Le programme est fini : ses gestionnaires ne doivent plus servir. Rend le signal d'arrêt qu'il a reçu.
pub fn finish() -> Option<c_int> {
    let mut asked = ASKED.lock().unwrap_or_else(|e| e.into_inner());
    for (s, a) in asked.iter_mut().enumerate() {
        if a.take().is_some_and(|a| !matches!(a.sa_sigaction, SIG_DFL | SIG_IGN)) { unsafe { libc::signal(s as c_int, SIG_DFL); } }
    }
    Some(STOP.swap(0, SeqCst)).filter(|s| *s != 0)
}

/// `sigaction` du programme.
///
/// # Safety
/// Mêmes conditions que `libc::sigaction`.
pub unsafe fn action(signal: c_int, new: *const libc::sigaction, old: *mut libc::sigaction) -> c_int {
    unsafe {
        // Les fautes de mémoire et d'instruction restent celles de la machine : on annonce un gestionnaire déjà posé.
        if matches!(signal, libc::SIGSEGV | libc::SIGBUS | libc::SIGILL | libc::SIGFPE) {
            if !old.is_null() { *old = zeroed(); (*old).sa_sigaction = SIG_IGN; }
            return 0;
        }
        let (mut real, mut was): (libc::sigaction, libc::sigaction) = (zeroed(), zeroed());
        let own = !new.is_null() && !matches!((*new).sa_sigaction, SIG_DFL | SIG_IGN);
        if own && !ready() { *libc::__errno_location() = libc::EAGAIN; return -1; }
        // Noté avant d'être posé, pour qu'un signal immédiat trouve son gestionnaire.
        let mut asked = ASKED.lock().unwrap_or_else(|e| e.into_inner());
        if !new.is_null() {
            real = *new;
            if own { real.sa_sigaction = note as *const () as usize; real.sa_flags |= libc::SA_SIGINFO; }
        }
        let r = libc::sigaction(signal, if new.is_null() { new } else { &real }, &mut was);
        if r != 0 { return r; }
        let slot = &mut asked[signal as usize];
        if !old.is_null() { *old = match *slot { Some(a) if was.sa_sigaction == note as *const () as usize => a, _ => was }; }
        if !new.is_null() { *slot = Some(*new); }
        0
    }
}
/// `signal` du programme.
///
/// # Safety
/// Mêmes conditions que `libc::signal`.
pub unsafe fn simple(signal: c_int, handler: usize) -> usize {
    unsafe {
        let (mut new, mut old): (libc::sigaction, libc::sigaction) = (zeroed(), zeroed());
        new.sa_sigaction = handler;
        new.sa_flags = libc::SA_RESTART;
        if action(signal, &new, &mut old) != 0 { SIG_ERR } else { old.sa_sigaction }
    }
}
