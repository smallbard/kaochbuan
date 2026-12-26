//! Plusieurs threads dans une même machine. Le code déjà traduit s'exécute en parallèle, sans verrou. Deux choses
//! demandent l'exclusivité :
//! - traduire, optimiser, consulter les tables ou rust-analyzer : un seul thread à la fois (`Machine::locked`),
//!   pendant que les autres continuent d'exécuter ;
//! - recharger : tous les threads s'arrêtent d'abord à un point de passage (`Machine::alone`). Un thread en appel
//!   natif ne compte pas : il attendra à son retour.
use std::{cell::{Cell, RefCell}, marker::PhantomData, sync::{Arc, Condvar, Mutex, MutexGuard, atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering::{Acquire, Relaxed, Release, SeqCst}}}, time::Duration};

use crate::interp::{Fault, Machine, STACK};

/// Valeur d'un mot, lue et remplacée par plusieurs threads. Le code machine la lit directement.
#[repr(transparent)]
pub struct Shared<T>(AtomicUsize, PhantomData<Cell<T>>);
pub trait Word: Copy { fn word(self) -> usize; /// # Safety
    /// `w` doit venir de `word`.
    unsafe fn from(w: usize) -> Self; }
impl Word for u32 { fn word(self) -> usize { self as usize } unsafe fn from(w: usize) -> u32 { w as u32 } }
impl Word for usize { fn word(self) -> usize { self } unsafe fn from(w: usize) -> usize { w } }
impl Word for bool { fn word(self) -> usize { self as usize } unsafe fn from(w: usize) -> bool { w != 0 } }
impl<T> Word for Option<&T> { fn word(self) -> usize { self.map_or(0, |p| p as *const T as usize) } unsafe fn from(w: usize) -> Self { unsafe { (w as *const T).as_ref() } } }
impl<T: Word> Shared<T> {
    pub fn new(v: T) -> Self { Shared(AtomicUsize::new(v.word()), PhantomData) }
    #[inline(always)]
    pub fn get(&self) -> T { unsafe { T::from(self.0.load(Acquire)) } }
    /// Tout ce qui a été écrit avant est visible de qui lit la nouvelle valeur.
    #[inline(always)]
    pub fn set(&self, v: T) { self.0.store(v.word(), Release) }
    pub fn replace(&self, v: T) -> T { unsafe { T::from(self.0.swap(v.word(), SeqCst)) } }
}
impl<T: Word> Default for Shared<T> { fn default() -> Self { Shared(AtomicUsize::new(0), PhantomData) } }
impl Shared<u32> {
    /// Compte un passage. Deux threads peuvent n'en compter qu'un : ce n'est qu'une mesure d'usage.
    #[inline(always)]
    pub fn tick(&self) -> u32 { let n = self.0.load(Relaxed) as u32 + 1; self.0.store(n as usize, Relaxed); n }
}

/// Arrêt général et liste des threads.
#[derive(Default)]
pub struct World { stop: AtomicUsize, threads: Mutex<Vec<Ref>>, gate: Mutex<()>, resumed: Condvar, compiler: Mutex<()> }
struct Ref(*const Thread);
// Un thread se retire de la liste avant de disparaître.
unsafe impl Send for Ref {}
fn grab<T>(m: &Mutex<T>) -> MutexGuard<'_, T> { m.lock().unwrap_or_else(|e| e.into_inner()) }
impl World {
    /// Adresse de la demande d'arrêt, lue directement par le code machine.
    pub fn asked(&self) -> usize { self.stop.as_ptr() as usize }
    /// Un rechargement attend que tous les threads s'arrêtent.
    #[inline(always)]
    pub fn contended(&self) -> bool { self.stop.load(Relaxed) != 0 }
    fn enter(&self, t: &Thread) {
        loop {
            // Annoncé avant de regarder : soit l'arrêt nous voit, soit nous le voyons.
            t.active.store(true, SeqCst);
            if self.stop.load(SeqCst) == 0 { return; }
            t.active.store(false, SeqCst);
            let mut g = grab(&self.gate);
            while self.stop.load(SeqCst) != 0 { g = self.resumed.wait(g).unwrap_or_else(|e| e.into_inner()); }
        }
    }
    fn leave(&self, t: &Thread) { t.active.store(false, Release); }
}
/// Un `fork` ne garde que le thread qui l'appelle. Si un autre traduisait, ou arrêtait tout le monde, l'enfant attendrait
/// pour toujours : le `fork` attend donc son tour pour traduire, et l'enfant annule un arrêt demandé.
pub fn guard_fork(w: &Arc<World>) {
    static WORLD: AtomicPtr<World> = AtomicPtr::new(std::ptr::null_mut());
    static ONCE: std::sync::Once = std::sync::Once::new();
    thread_local! { static HELD: Cell<Option<MutexGuard<'static, ()>>> = const { Cell::new(None) }; }
    extern "C" fn before() {
        // Un thread en pleine traduction a déjà le verrou.
        let (c, w) = (CURRENT.get(), WORLD.load(SeqCst));
        if c.is_null() || unsafe { !std::ptr::eq(Arc::as_ptr(&(*c).world), w) || (*c).busy.get() != 0 } { return; }
        let _ = HELD.try_with(|h| h.set(Some(grab(unsafe { &(*w).compiler }))));
    }
    extern "C" fn parent() { let _ = HELD.try_with(|h| h.take()); }
    extern "C" fn child() {
        parent();
        if let Some(w) = unsafe { WORLD.load(SeqCst).as_ref() } { w.stop.store(0, SeqCst); }
    }
    // Gardé pour toujours : un `fork` peut venir après la fin de la machine.
    if WORLD.load(SeqCst) != Arc::as_ptr(w) as *mut _ { WORLD.store(Arc::into_raw(w.clone()) as *mut _, SeqCst); }
    ONCE.call_once(|| unsafe { libc::pthread_atfork(Some(before), Some(parent), Some(child)); });
}
/// Rend ce qui est pris, aussi en cas de panique.
struct Finally<F: FnMut()>(F);
impl<F: FnMut()> Drop for Finally<F> { fn drop(&mut self) { (self.0)() } }

/// Appelée laissée en suspens par du code machine : de quoi reconstruire son cadre dans l'interpréteur.
pub struct Rec { pub code: *const (), pub pc: u32, pub base: *mut u8, pub sp: usize, pub out: *mut u8 }

/// Ce qui appartient à un thread : sa pile d'interprétation et ses `#[thread_local]`. Le code machine lit
/// directement les premiers champs.
pub struct Thread {
    /// Premier octet libre de la pile d'interprétation, et sa fin.
    pub sp: Cell<usize>, pub end: usize,
    /// En dessous, le code machine n'appelle plus directement : il resterait trop peu de pile à l'hôte.
    pub low: usize,
    /// Appelées en suspens, de la plus profonde à la plus proche de l'interpréteur.
    pub recs: RefCell<Vec<Rec>>,
    machine: usize, pub stack: *mut u8,
    /// Exécute du code de la machine : un rechargement doit l'attendre.
    active: AtomicBool,
    /// Traductions et constantes en cours dans ce thread, qui tient alors le verrou de traduction.
    pub busy: Cell<u32>,
    /// Erreur survenue dans un rappel depuis du code natif.
    pub failed: Cell<Option<Fault>>,
    pub exiting: Cell<Option<i32>>,
    /// Charge du dernier panic sorti de `exec`.
    pub unwound: Cell<[usize; 2]>,
    world: Arc<World>,
    locals: RefCell<Vec<(usize, *mut u8, std::alloc::Layout)>>, version: Cell<u32>, exit: RefCell<Vec<(usize, *mut u8)>> }
impl Drop for Thread {
    fn drop(&mut self) {
        unsafe {
            CURRENT.set(std::ptr::null());
            grab(&self.world.threads).retain(|r| !std::ptr::eq(r.0, self));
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

/// Une erreur de la machine termine le code lancé dans ce thread, sans personne pour la recevoir : le programme
/// attendrait ce thread sans fin. Elle est donc affichée, et arrête le programme si `stop`.
pub fn report(stop: bool) {
    let Some(t) = (unsafe { CURRENT.get().as_ref() }) else { return };
    let Some(Fault::Error(e) | Fault::Panic(e)) = t.failed.take() else { return };
    eprintln!("[kaochbuan] arrêt d'un thread : {e}");
    if stop { std::process::exit(1); }
}

struct Start { machine: crate::interp::Handle, f: extern "C" fn(*mut u8) -> *mut u8, arg: *mut u8 }
extern "C" fn start(s: *mut Start) -> *mut u8 {
    let s = unsafe { Box::from_raw(s) };
    let m = s.machine.get();
    let r = (s.f)(s.arg);
    report(!m.live);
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

/// Limite basse de la pile de l'hôte pour les appels directs : un quart reste pour la traduction.
fn low() -> usize {
    unsafe {
        let mut a: libc::pthread_attr_t = std::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut a) != 0 { return usize::MAX; }
        let (mut p, mut n) = (std::ptr::null_mut(), 0);
        libc::pthread_attr_getstack(&a, &mut p, &mut n);
        libc::pthread_attr_destroy(&mut a);
        p as usize + n / 4
    }
}

impl<'db> Machine<'db> {
    /// État du thread courant ; il vit jusqu'à la fin du thread.
    pub fn thread(&self) -> &'static Thread {
        let me = self as *const _ as usize;
        let c = CURRENT.get();
        if !c.is_null() && unsafe { (*c).machine } == me { return unsafe { &*c }; }
        THREADS.with(|l| {
            let mut l = l.borrow_mut();
            let i = l.iter().position(|t| t.machine == me).unwrap_or_else(|| {
                let p = unsafe { libc::mmap(std::ptr::null_mut(), STACK, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0) };
                assert!(p != libc::MAP_FAILED, "pile d'interprétation");
                l.push(Box::new(Thread { sp: Cell::new(p as usize), end: p as usize + STACK, low: low(), recs: Default::default(), machine: me, stack: p as *mut u8, active: Default::default(), busy: Default::default(), failed: Default::default(), exiting: Default::default(), unwound: Default::default(), world: self.world.clone(), locals: Default::default(), version: Cell::new(0), exit: Default::default() }));
                grab(&self.world.threads).push(Ref(&**l.last().unwrap()));
                l.len() - 1
            });
            CURRENT.set(&*l[i]);
            unsafe { &*(&*l[i] as *const Thread) }
        })
    }
    /// Exécute `f` comme code du programme : un rechargement attendra sa fin, ou son prochain point de passage.
    pub fn inside<R>(&self, f: impl FnOnce() -> R) -> R {
        let t = self.thread();
        if t.active.load(Relaxed) || t.busy.get() != 0 { return f(); }
        self.world.enter(t);
        let _end = Finally(|| self.world.leave(t));
        f()
    }
    /// Exécute `f` avec les tables et la base de rust-analyzer pour soi.
    pub fn locked<R>(&self, f: impl FnOnce() -> R) -> R {
        let t = self.thread();
        if t.busy.get() != 0 { return f(); }
        self.inside(|| {
            let _g = grab(&self.world.compiler);
            self.with_base(t, f)
        })
    }
    fn with_base<R>(&self, t: &Thread, f: impl FnOnce() -> R) -> R {
        t.busy.set(t.busy.get() + 1);
        let _end = Finally(|| t.busy.set(t.busy.get() - 1));
        if t.version.replace(self.version.get()) != self.version.get() { self.cx.renew(); }
        hir_ty::attach_db(self.cx.db, f)
    }
    /// Exécute `f` quand plus aucun thread n'exécute de code de la machine. `None` : ce thread est lui-même au
    /// milieu d'une traduction.
    pub fn alone<R>(&self, f: impl FnOnce() -> R) -> Option<R> {
        let (t, w) = (self.thread(), &self.world);
        if t.busy.get() != 0 || t.active.load(Relaxed) { return None; }
        let _one = grab(&self.stopping);
        w.stop.store(1, SeqCst);
        let _end = Finally(|| { let _g = grab(&w.gate); w.stop.store(0, SeqCst); w.resumed.notify_all(); });
        let mut turns = 0;
        // Relue à chaque tour : un thread peut disparaître entre-temps.
        while grab(&w.threads).iter().any(|r| unsafe { (*r.0).active.load(SeqCst) }) {
            turns += 1;
            if turns < 50 { std::thread::yield_now(); } else { std::thread::sleep(Duration::from_micros(20)); }
        }
        let _g = grab(&w.compiler);
        Some(self.with_base(t, f))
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
    /// Exécute du code natif, qui n'empêche pas un rechargement.
    pub fn outside(&self, f: impl FnOnce()) {
        let t = self.thread();
        if t.busy.get() != 0 { return f(); }
        self.world.leave(t);
        f();
        // Reprendre ne doit pas changer l'erreur laissée par la fonction native.
        unsafe { let e = *libc::__errno_location(); self.world.enter(t); *libc::__errno_location() = e; }
    }
    /// Point de passage : laisse faire un rechargement qui attend.
    #[cold]
    pub fn pause(&self) {
        let t = self.thread();
        if t.busy.get() != 0 { return; }
        self.world.leave(t);
        self.world.enter(t);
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
