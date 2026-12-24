//! Plusieurs threads, une seule machine : un verrou global, rendu pendant les appels natifs.
use std::{cell::{Cell, RefCell}, sync::{Condvar, Mutex, atomic::{AtomicUsize, Ordering::Relaxed}}, time::Duration};

use crate::interp::{Machine, STACK};

/// Temps laissé au thread qui tient le verrou avant de lui demander sa place.
const QUANTUM: Duration = Duration::from_millis(2);

/// Verrou à quantum. Un appel natif court peut reprendre le verrou sans changement de thread ; un thread qui
/// attend depuis trop longtemps demande sa place, et le code en cours la cède au prochain point de passage.
#[derive(Default)]
pub struct Lock { state: Mutex<State>, free: Condvar, switched: Condvar, waiting: AtomicUsize, asked: AtomicUsize }
/// Tenu ou non, et nombre de prises depuis le début.
#[derive(Default)]
struct State { held: bool, turns: u64 }
impl Lock {
    fn take(&self) {
        let mut s = self.state.lock().unwrap();
        if s.held {
            self.waiting.fetch_add(1, Relaxed);
            while s.held {
                let before = s.turns;
                let late;
                (s, late) = { let (s, t) = self.free.wait_timeout(s, QUANTUM).unwrap(); (s, t.timed_out()) };
                if late && s.held && s.turns == before { self.asked.store(1, Relaxed); }
            }
            self.waiting.fetch_sub(1, Relaxed);
        }
        s.held = true;
        s.turns += 1;
        self.asked.store(0, Relaxed);
        self.switched.notify_all();
    }
    /// `yield_now` : ne revient qu'une fois le verrou pris par un autre, s'il y en a un.
    fn give(&self, yield_now: bool) {
        let mut s = self.state.lock().unwrap();
        s.held = false;
        self.free.notify_one();
        if yield_now {
            let before = s.turns;
            while self.waiting.load(Relaxed) != 0 && s.turns == before { s = self.switched.wait_timeout(s, QUANTUM).unwrap().0; }
        }
    }
    /// Adresse de la demande, lue directement par le code machine.
    pub fn asked(&self) -> usize { self.asked.as_ptr() as usize }
    /// Un autre thread attend depuis trop longtemps.
    #[inline(always)]
    pub fn contended(&self) -> bool { self.asked.load(Relaxed) != 0 }
    /// Un autre thread attend.
    pub fn crowded(&self) -> bool { self.waiting.load(Relaxed) != 0 }
}

/// Ce qui appartient à un thread : sa pile d'interprétation et ses `#[thread_local]`.
pub struct Thread { machine: usize, stack: *mut u8, sp: Cell<usize>, held: Cell<bool>, locals: RefCell<Vec<(usize, *mut u8, std::alloc::Layout)>>, version: Cell<u32>, exit: RefCell<Vec<(usize, *mut u8)>> }
impl Drop for Thread {
    fn drop(&mut self) {
        unsafe {
            for (_, p, l) in self.locals.borrow().iter() { std::alloc::dealloc(*p, *l); }
            libc::munmap(self.stack as *mut _, STACK);
        }
    }
}
thread_local! {
    static THREADS: RefCell<Vec<Box<Thread>>> = const { RefCell::new(vec![]) };
    /// État de la dernière machine utilisée par ce thread.
    static CURRENT: Cell<*const Thread> = const { Cell::new(std::ptr::null()) };
}
/// Remplace `__cxa_thread_atexit_impl` : la machine détruit elle-même les `thread_local!` du programme, tant
/// que ses propres données de thread existent encore.
pub extern "C" fn at_thread_exit(f: usize, p: *mut u8, _: *mut u8) -> i32 { unsafe { (*CURRENT.get()).exit.borrow_mut().push((f, p)); } 0 }

struct Start { machine: crate::interp::Handle, f: extern "C" fn(*mut u8) -> *mut u8, arg: *mut u8 }
extern "C" fn start(s: *mut Start) -> *mut u8 {
    let s = unsafe { Box::from_raw(s) };
    let m = s.machine.get();
    let r = (s.f)(s.arg);
    m.finish_thread();
    m.threads.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
    r
}
/// `pthread_create`, suivi des destructeurs de thread du programme.
pub unsafe fn create(m: crate::interp::Handle, a: &[*mut u8]) -> i32 {
    unsafe {
        let s = Box::into_raw(Box::new(Start { machine: m, f: *(a[2] as *const _), arg: *(a[3] as *const _) }));
        let f: extern "C" fn(*mut Start) -> *mut u8 = start;
        let threads = &(*s).machine.get().threads as *const AtomicUsize;
        (*threads).fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        let r = libc::pthread_create(*(a[0] as *const _), *(a[1] as *const _), std::mem::transmute::<extern "C" fn(*mut Start) -> *mut u8, extern "C" fn(*mut libc::c_void) -> *mut libc::c_void>(f), s as *mut _);
        if r != 0 { (*threads).fetch_sub(1, std::sync::atomic::Ordering::SeqCst); drop(Box::from_raw(s)); }
        r
    }
}

impl<'db> Machine<'db> {
    /// État du thread courant ; il vit jusqu'à la fin du thread.
    fn thread(&self) -> &'static Thread {
        let me = self as *const _ as usize;
        THREADS.with(|l| {
            let mut l = l.borrow_mut();
            let i = l.iter().position(|t| t.machine == me).unwrap_or_else(|| {
                let p = unsafe { libc::mmap(std::ptr::null_mut(), STACK, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0) };
                assert!(p != libc::MAP_FAILED, "pile d'interprétation");
                l.push(Box::new(Thread { machine: me, stack: p as *mut u8, sp: Cell::new(0), held: Cell::new(false), locals: Default::default(), version: Cell::new(0), exit: Default::default() }));
                l.len() - 1
            });
            unsafe { &*(&*l[i] as *const Thread) }
        })
    }
    fn take(&self, t: &Thread) { CURRENT.set(t); self.lock.take(); t.held.set(true); self.stack.set(t.stack); self.sp.set(t.sp.get()); if t.version.replace(self.version.get()) != self.version.get() { self.cx.renew(); } }
    fn give(&self, t: &Thread, yield_now: bool) { t.sp.set(self.sp.get()); t.held.set(false); self.lock.give(yield_now); }

    /// Exécute `f` avec la machine pour soi.
    pub fn inside<R>(&self, f: impl FnOnce() -> R) -> R {
        let t = self.thread();
        if t.held.get() { return f(); }
        self.take(t);
        let r = hir_ty::attach_db(self.cx.db, f);
        self.give(t, false);
        r
    }
    /// Détruit les `thread_local!` du thread courant, les derniers créés d'abord.
    pub fn finish_thread(&self) {
        loop {
            let Some((f, p)) = self.thread().exit.borrow_mut().pop() else { break };
            unsafe { std::mem::transmute::<usize, extern "C" fn(*mut u8)>(f)(p); }
        }
        // Comme la libc : plusieurs tours, car un destructeur peut remplir une autre clé.
        for _ in 0..4 {
            let keys = self.keys.lock().unwrap().clone();
            let mut again = false;
            for (k, f) in keys {
                unsafe {
                    let p = libc::pthread_getspecific(k);
                    if p.is_null() { continue; }
                    libc::pthread_setspecific(k, std::ptr::null());
                    again = true;
                    std::mem::transmute::<usize, extern "C" fn(*mut libc::c_void)>(f)(p);
                }
            }
            if !again { return; }
        }
    }
    /// Exécute du code natif, pendant que d'autres threads utilisent la machine.
    pub fn outside(&self, f: impl FnOnce()) {
        // Une statique en cours d'évaluation est déjà dans la table : aucun autre thread ne doit la voir.
        if self.translating.get() != 0 { return f(); }
        let t = self.thread();
        self.give(t, self.lock.contended());
        f();
        // Reprendre le verrou ne doit pas changer l'erreur laissée par la fonction native.
        unsafe { let e = *libc::__errno_location(); self.take(t); *libc::__errno_location() = e; }
    }
    /// Laisse passer un thread qui attend.
    #[cold]
    pub fn pause(&self) {
        if self.translating.get() != 0 { return; }
        let t = self.thread();
        self.give(t, true);
        self.take(t);
    }
    /// Adresse de la copie d'une statique `#[thread_local]` pour ce thread.
    pub fn local(&self, model: *const u8, l: std::alloc::Layout) -> *mut u8 {
        let mut v = self.thread().locals.borrow_mut();
        if let Some(x) = v.iter().find(|x| x.0 == model as usize) { return x.1; }
        let p = unsafe { let p = std::alloc::alloc(l); std::ptr::copy(model, p, l.size()); p };
        v.push((model as usize, p, l));
        p
    }
}
