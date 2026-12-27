//! Several threads in the same machine. Code already translated runs in parallel, without a lock. Two things
//! require exclusivity:
//! - translating, optimizing, consulting the tables or rust-analyzer: a single thread at a time (`Machine::locked`),
//!   while the others keep running;
//! - reloading: all threads first stop at a safepoint (`Machine::alone`). A thread in a native
//!   call does not count: it will wait when it returns.
use std::{
    cell::{Cell, RefCell},
    marker::PhantomData,
    sync::{
        Arc, Condvar, Mutex, MutexGuard,
        atomic::{
            AtomicBool, AtomicPtr, AtomicU32, AtomicUsize,
            Ordering::{Acquire, Relaxed, Release, SeqCst},
        },
    },
    time::Duration,
};

use crate::interp::{Fault, Machine, STACK};

/// Value of a word, read and replaced by several threads. The machine code reads it directly.
#[repr(transparent)]
pub struct Shared<T>(AtomicUsize, PhantomData<Cell<T>>);
pub trait Word: Copy {
    fn word(self) -> usize;
    /// # Safety
    /// `w` must come from `word`.
    unsafe fn from(w: usize) -> Self;
}
impl Word for usize {
    fn word(self) -> usize {
        self
    }
    unsafe fn from(w: usize) -> usize {
        w
    }
}
impl Word for bool {
    fn word(self) -> usize {
        self as usize
    }
    unsafe fn from(w: usize) -> bool {
        w != 0
    }
}
impl<T> Word for Option<&T> {
    fn word(self) -> usize {
        self.map_or(0, |p| p as *const T as usize)
    }
    unsafe fn from(w: usize) -> Self {
        unsafe { (w as *const T).as_ref() }
    }
}
impl<T: Word> Shared<T> {
    pub fn new(v: T) -> Self {
        Shared(AtomicUsize::new(v.word()), PhantomData)
    }
    #[inline(always)]
    pub fn get(&self) -> T {
        unsafe { T::from(self.0.load(Acquire)) }
    }
    /// Everything written before is visible to whoever reads the new value.
    #[inline(always)]
    pub fn set(&self, v: T) {
        self.0.store(v.word(), Release);
    }
    pub fn replace(&self, v: T) -> T {
        unsafe { T::from(self.0.swap(v.word(), SeqCst)) }
    }
}
impl<T: Word> Default for Shared<T> {
    fn default() -> Self {
        Shared(AtomicUsize::new(0), PhantomData)
    }
}
/// Counter of passes. All of them are side by side, away from what they count: a session that shares the code of its base
/// would otherwise copy a page of it for almost each function that it runs.
pub struct Count(&'static AtomicU32);
impl Count {
    /// Counts a pass. Two threads may count only one: it is only a usage measurement.
    #[inline(always)]
    pub fn tick(&self) -> u32 {
        let n = self.0.load(Relaxed) + 1;
        self.0.store(n, Relaxed);
        n
    }
    #[inline(always)]
    pub fn set(&self, n: u32) {
        self.0.store(n, Relaxed);
    }
}
impl Default for Count {
    fn default() -> Self {
        static FREE: Mutex<&[AtomicU32]> = Mutex::new(&[]);
        let mut free = grab(&FREE);
        if free.is_empty() {
            *free = Box::leak((0..1 << 14).map(|_| AtomicU32::new(0)).collect());
        }
        let (first, rest) = free.split_first().expect("filled above");
        *free = rest;
        Count(first)
    }
}

/// Table of the machine that the translation lock protects: a `RefCell`, whose debug builds check that this thread holds the
/// lock.
pub struct Table<T>(RefCell<T>);
impl<T: Default> Default for Table<T> {
    fn default() -> Self {
        Table(Default::default())
    }
}
impl<T> Table<T> {
    #[track_caller]
    fn held(&self) -> &RefCell<T> {
        // Without `CURRENT`, no code has run in this thread: the machine is being built.
        debug_assert!(
            unsafe { CURRENT.get().as_ref() }.is_none_or(|t| t.busy.get() != 0),
            "table used without the translation lock"
        );
        &self.0
    }
    #[track_caller]
    pub fn borrow(&self) -> std::cell::Ref<'_, T> {
        self.held().borrow()
    }
    #[track_caller]
    pub fn borrow_mut(&self) -> std::cell::RefMut<'_, T> {
        self.held().borrow_mut()
    }
}

/// General stop and list of the threads.
#[derive(Default)]
pub struct World {
    stop: AtomicUsize,
    threads: Mutex<Vec<Ref>>,
    gate: Mutex<()>,
    resumed: Condvar,
    compiler: Mutex<()>,
}
struct Ref(*const Thread);
// A thread leaves the list before disappearing.
unsafe impl Send for Ref {}
fn grab<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}
impl World {
    /// Address of the stop request, read directly by the machine code.
    pub fn asked(&self) -> usize {
        self.stop.as_ptr() as usize
    }
    /// A reload is waiting for all threads to stop.
    #[inline(always)]
    pub fn contended(&self) -> bool {
        self.stop.load(Relaxed) != 0
    }
    fn enter(&self, t: &Thread) {
        loop {
            // Announced before looking: either the stop sees us, or we see it.
            t.active.store(true, SeqCst);
            if self.stop.load(SeqCst) == 0 {
                return;
            }
            t.active.store(false, SeqCst);
            let mut g = grab(&self.gate);
            while self.stop.load(SeqCst) != 0 {
                g = self.resumed.wait(g).unwrap_or_else(|e| e.into_inner());
            }
        }
    }
    fn leave(&self, t: &Thread) {
        t.active.store(false, Release);
    }
}
/// A `fork` only keeps the thread that calls it. If another one was translating, or stopping everyone, the child would
/// wait forever: the `fork` therefore waits for its turn to translate, and the child cancels a requested stop.
pub fn guard_fork(w: &Arc<World>) {
    static WORLD: AtomicPtr<World> = AtomicPtr::new(std::ptr::null_mut());
    static ONCE: std::sync::Once = std::sync::Once::new();
    thread_local! {
        static HELD: Cell<Option<MutexGuard<'static, ()>>> = const { Cell::new(None) };
        static SIGNALS: Cell<Option<crate::signal::Forking>> = const { Cell::new(None) };
    }
    extern "C" fn before() {
        let _ = SIGNALS.try_with(|s| s.set(Some(crate::signal::before_fork())));
        // A thread in the middle of a translation already has the lock.
        let (c, w) = (CURRENT.get(), WORLD.load(SeqCst));
        if c.is_null() || unsafe { !std::ptr::eq(Arc::as_ptr(&(*c).world), w) || (*c).busy.get() != 0 } {
            return;
        }
        let _ = HELD.try_with(|h| h.set(Some(grab(unsafe { &(*w).compiler }))));
    }
    extern "C" fn parent() {
        let _ = HELD.try_with(|h| h.take());
        let _ = SIGNALS.try_with(|s| s.take().map(|f| crate::signal::after_fork(f, false)));
    }
    extern "C" fn child() {
        let _ = HELD.try_with(|h| h.take());
        if let Some(w) = unsafe { WORLD.load(SeqCst).as_ref() } {
            w.stop.store(0, SeqCst);
        }
        let _ = SIGNALS.try_with(|s| s.take().map(|f| crate::signal::after_fork(f, true)));
    }
    // Kept forever: a `fork` can come after the end of the machine.
    if !std::ptr::eq(WORLD.load(SeqCst), Arc::as_ptr(w)) {
        WORLD.store(Arc::into_raw(w.clone()) as *mut _, SeqCst);
    }
    ONCE.call_once(|| unsafe {
        libc::pthread_atfork(Some(before), Some(parent), Some(child));
    });
}
/// Gives back what is taken, also in case of panic.
struct Finally<F: FnMut()>(F);
impl<F: FnMut()> Drop for Finally<F> {
    fn drop(&mut self) {
        (self.0)();
    }
}

/// Callee left pending by machine code: what is needed to rebuild its frame in the interpreter.
pub struct Rec {
    pub code: *const (),
    pub pc: u32,
    pub base: *mut u8,
    pub sp: usize,
    pub out: *mut u8,
}

/// What belongs to a thread: its interpretation stack and its `#[thread_local]`s. The machine code reads
/// the first fields directly.
pub struct Thread {
    /// First free byte of the interpretation stack, and its end.
    pub sp: Cell<usize>,
    pub end: usize,
    /// Below this, the machine code no longer calls directly: too little stack would remain for the host.
    pub low: usize,
    /// Pending callees, from the deepest to the closest to the interpreter.
    pub recs: RefCell<Vec<Rec>>,
    machine: usize,
    pub stack: *mut u8,
    /// Runs code of the machine: a reload must wait for it.
    active: AtomicBool,
    /// Translations and constants in progress in this thread, which then holds the translation lock.
    pub busy: Cell<u32>,
    /// Error that occurred in a callback from native code.
    pub failed: Cell<Option<Fault>>,
    pub exiting: Cell<Option<i32>>,
    /// Payload of the last panic that left `exec`.
    pub unwound: Cell<[usize; 2]>,
    world: Arc<World>,
    locals: RefCell<Vec<(usize, *mut u8, std::alloc::Layout)>>,
    version: Cell<u32>,
    exit: RefCell<Vec<(usize, *mut u8)>>,
}
impl Drop for Thread {
    fn drop(&mut self) {
        unsafe {
            CURRENT.set(std::ptr::null());
            grab(&self.world.threads).retain(|r| !std::ptr::eq(r.0, self));
            for (_, p, l) in self.locals.borrow().iter() {
                std::alloc::dealloc(*p, *l);
            }
            libc::munmap(self.stack as *mut _, STACK);
        }
    }
}
thread_local! {
    // Boxed: `CURRENT` and the machine code keep the address of a `Thread`.
    #[allow(clippy::vec_box)]
    static THREADS: RefCell<Vec<Box<Thread>>> = const { RefCell::new(vec![]) };
    /// State of the last machine used by this thread.
    static CURRENT: Cell<*const Thread> = const { Cell::new(std::ptr::null()) };
}
/// Replaces `__cxa_thread_atexit_impl`: the machine drops the `thread_local!`s of the program itself, while
/// its own thread data still exists.
pub extern "C" fn at_thread_exit(f: usize, p: *mut u8, _: *mut u8) -> i32 {
    unsafe {
        (*CURRENT.get()).exit.borrow_mut().push((f, p));
    }
    0
}

/// An error of the machine ends the code started in this thread, with nobody to receive it: the program
/// would wait for this thread endlessly. It is therefore printed, and stops the program if `stop`.
pub fn report(stop: bool) {
    let Some(t) = (unsafe { CURRENT.get().as_ref() }) else { return };
    let Some(Fault::Error(e) | Fault::Panic(e)) = t.failed.take() else { return };
    eprintln!("[kaochbuan] a thread stopped: {e}");
    if stop {
        std::process::exit(1);
    }
}

struct Start {
    machine: crate::interp::Handle,
    f: extern "C" fn(*mut u8) -> *mut u8,
    arg: *mut u8,
}
extern "C" fn start(s: *mut Start) -> *mut u8 {
    let s = unsafe { Box::from_raw(s) };
    let m = s.machine.get();
    let r = (s.f)(s.arg);
    report(!m.live || m.strict.get());
    m.finish_thread();
    m.threads.fetch_sub(1, SeqCst);
    r
}
/// `pthread_create`, followed by the thread destructors of the program.
pub unsafe fn create(m: crate::interp::Handle, a: &[*mut u8]) -> i32 {
    unsafe {
        let s = Box::into_raw(Box::new(Start { machine: m, f: *(a[2] as *const _), arg: *(a[3] as *const _) }));
        let f: extern "C" fn(*mut Start) -> *mut u8 = start;
        let threads = &(*s).machine.get().threads as *const AtomicUsize;
        (*threads).fetch_add(1, SeqCst);
        let r = libc::pthread_create(
            *(a[0] as *const _),
            *(a[1] as *const _),
            std::mem::transmute::<
                extern "C" fn(*mut Start) -> *mut u8,
                extern "C" fn(*mut libc::c_void) -> *mut libc::c_void,
            >(f),
            s as *mut _,
        );
        if r != 0 {
            (*threads).fetch_sub(1, SeqCst);
            drop(Box::from_raw(s));
        }
        r
    }
}

/// Low limit of the host stack for direct calls: a quarter remains for translation.
fn low() -> usize {
    unsafe {
        let mut a: libc::pthread_attr_t = std::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut a) != 0 {
            return usize::MAX;
        }
        let (mut p, mut n) = (std::ptr::null_mut(), 0);
        libc::pthread_attr_getstack(&a, &mut p, &mut n);
        libc::pthread_attr_destroy(&mut a);
        p as usize + n / 4
    }
}

impl<'db> Machine<'db> {
    /// State of the current thread; it lives until the end of the thread.
    pub fn thread(&self) -> &'static Thread {
        let me = self as *const _ as usize;
        let c = CURRENT.get();
        if !c.is_null() && unsafe { (*c).machine } == me {
            return unsafe { &*c };
        }
        THREADS.with(|l| {
            let mut l = l.borrow_mut();
            let i = l.iter().position(|t| t.machine == me).unwrap_or_else(|| {
                let p = unsafe {
                    libc::mmap(
                        std::ptr::null_mut(),
                        STACK,
                        libc::PROT_READ | libc::PROT_WRITE,
                        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                        -1,
                        0,
                    )
                };
                assert!(p != libc::MAP_FAILED, "interpretation stack");
                l.push(Box::new(Thread {
                    sp: Cell::new(p as usize),
                    end: p as usize + STACK,
                    low: low(),
                    recs: Default::default(),
                    machine: me,
                    stack: p as *mut u8,
                    active: Default::default(),
                    busy: Default::default(),
                    failed: Default::default(),
                    exiting: Default::default(),
                    unwound: Default::default(),
                    world: self.world.clone(),
                    locals: Default::default(),
                    version: Cell::new(0),
                    exit: Default::default(),
                }));
                grab(&self.world.threads).push(Ref(&**l.last().unwrap()));
                l.len() - 1
            });
            CURRENT.set(&*l[i]);
            unsafe { &*(&*l[i] as *const Thread) }
        })
    }
    /// Runs `f` as code of the program: a reload will wait for its end, or its next safepoint.
    pub fn inside<R>(&self, f: impl FnOnce() -> R) -> R {
        let t = self.thread();
        if t.active.load(Relaxed) || t.busy.get() != 0 {
            return f();
        }
        self.world.enter(t);
        let _end = Finally(|| self.world.leave(t));
        f()
    }
    /// Runs `f` with the tables and rust-analyzer's database to itself.
    pub fn locked<R>(&self, f: impl FnOnce() -> R) -> R {
        let t = self.thread();
        if t.busy.get() != 0 {
            return f();
        }
        self.inside(|| {
            let _g = grab(&self.world.compiler);
            self.with_base(t, f)
        })
    }
    fn with_base<R>(&self, t: &Thread, f: impl FnOnce() -> R) -> R {
        t.busy.set(t.busy.get() + 1);
        let _end = Finally(|| t.busy.set(t.busy.get() - 1));
        if t.version.replace(self.version.get()) != self.version.get() {
            self.cx.renew();
        }
        hir_ty::attach_db(self.cx.db, f)
    }
    /// Runs `f` when no thread is running code of the machine any more. `None`: this thread is itself in the
    /// middle of a translation.
    pub fn alone<R>(&self, f: impl FnOnce() -> R) -> Option<R> {
        let (t, w) = (self.thread(), &self.world);
        if t.busy.get() != 0 || t.active.load(Relaxed) {
            return None;
        }
        let _one = grab(&self.stopping);
        w.stop.store(1, SeqCst);
        let _end = Finally(|| {
            let _g = grab(&w.gate);
            w.stop.store(0, SeqCst);
            w.resumed.notify_all();
        });
        let mut turns = 0;
        // Read again at each turn: a thread can disappear in the meantime.
        while grab(&w.threads).iter().any(|r| unsafe { (*r.0).active.load(SeqCst) }) {
            turns += 1;
            if turns < 50 {
                std::thread::yield_now();
            } else {
                std::thread::sleep(Duration::from_micros(20));
            }
        }
        let _g = grab(&w.compiler);
        Some(self.with_base(t, f))
    }
    /// Drops the `thread_local!`s of the current thread, the last created first.
    pub fn finish_thread(&self) {
        loop {
            let Some((f, p)) = self.thread().exit.borrow_mut().pop() else { break };
            unsafe {
                std::mem::transmute::<usize, extern "C" fn(*mut u8)>(f)(p);
            }
        }
        // Like the libc: several rounds, because a destructor can fill another key.
        for _ in 0..4 {
            let keys = self.keys.lock().unwrap().clone();
            let mut again = false;
            for (k, f) in keys {
                unsafe {
                    let p = libc::pthread_getspecific(k);
                    if p.is_null() {
                        continue;
                    }
                    libc::pthread_setspecific(k, std::ptr::null());
                    again = true;
                    std::mem::transmute::<usize, extern "C" fn(*mut libc::c_void)>(f)(p);
                }
            }
            if !again {
                return;
            }
        }
    }
    /// Runs native code, which does not prevent a reload.
    pub fn outside(&self, f: impl FnOnce()) {
        let t = self.thread();
        if t.busy.get() != 0 {
            return f();
        }
        self.world.leave(t);
        f();
        // Resuming must not change the error left by the native function.
        unsafe {
            let e = *libc::__errno_location();
            self.world.enter(t);
            *libc::__errno_location() = e;
        }
    }
    /// Safepoint: lets a waiting reload happen.
    #[cold]
    pub fn pause(&self) {
        let t = self.thread();
        if t.busy.get() != 0 {
            return;
        }
        self.world.leave(t);
        self.world.enter(t);
    }
    /// Address of the copy of a `#[thread_local]` static for this thread.
    ///
    /// # Safety
    /// `model` holds the initial value, of layout `l`, and never moves: its address identifies the static.
    pub unsafe fn local(&self, model: *const u8, l: std::alloc::Layout) -> *mut u8 {
        let mut v = self.thread().locals.borrow_mut();
        if let Some(x) = v.iter().find(|x| x.0 == model as usize) {
            return x.1;
        }
        let p = unsafe {
            let p = std::alloc::alloc(l);
            std::ptr::copy(model, p, l.size());
            p
        };
        v.push((model as usize, p, l));
        p
    }
}
