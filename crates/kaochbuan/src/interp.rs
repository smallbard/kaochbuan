//! The machine: function table, constants, and execution loop on native memory.
use std::{cell::Cell, collections::HashMap, rc::Rc};

use base_db::Crate;
use hir_def::hir::ExprId;
use hir_def::{DefWithBodyId, FunctionId, HasModule, Lookup, signatures::FunctionSignature};
use hir_ty::{
    InferBodyId,
    db::HirDatabase,
    next_solver::{GenericArgs, Ty},
};

use crate::{
    Res,
    code::*,
    il::*,
    lower::{self, Root},
    opt, shims,
    sync::{Table, Thread},
    ty::Cx,
};

/// Why the execution stopped.
#[derive(Debug, Clone)]
pub enum Fault {
    Panic(String),
    Error(String),
    /// The program called `exit`.
    Exit(i32),
}
impl From<String> for Fault {
    fn from(s: String) -> Fault {
        Fault::Error(s)
    }
}

/// Same beginning as `core::panic::Location`: the file name, the line and the column.
#[repr(C)]
struct Location<'db> {
    file: *const u8,
    len: usize,
    line: u32,
    col: u32,
    owner: InferBodyId<'db>,
    expr: ExprId,
}
#[repr(C)]
struct Unknown {
    file: &'static str,
    line: u32,
    col: u32,
}

/// Virtual table. The methods are looked up by concrete type at the first call.
#[repr(C)]
pub struct VTable<'db> {
    pub drop: usize,
    pub size: usize,
    pub align: usize,
    pub ty: Ty<'db>,
    /// After a reload that changed this type: the methods from before.
    pub old: Cell<Option<&'db Old<'db>>>,
}
type Old<'db> = Rc<HashMap<Inst<'db>, &'db Entry<'db>>>;

pub const STACK: usize = 64 << 20;
const HOT_CALL: u32 = 50;
const HOT_LOOP: u32 = 200;
const HOT_JIT: u32 = 1000;

pub struct Machine<'db> {
    pub cx: Cx<'db>,
    pub entries: Table<HashMap<Inst<'db>, &'db Entry<'db>>>,
    pub bodies: Table<HashMap<Key<'db>, Rc<Res<Body<'db>>>>>,
    pub constants: Table<HashMap<Inst<'db>, *mut u8>>,
    pub vtables: Table<HashMap<Ty<'db>, *const VTable<'db>>>,
    pub(crate) bytes: Table<HashMap<Box<[u8]>, *const u8>>,
    /// `TypeId` of each type, without its lifetimes: an address that nothing else has. Kept across reloads, because the
    /// program holds some of them.
    pub type_ids: Table<HashMap<Ty<'db>, usize>>,
    /// Threads, general stop and translation lock (see `sync`), which protects the tables above.
    pub world: std::sync::Arc<crate::sync::World>,
    /// A single reload at a time.
    pub stopping: std::sync::Mutex<()>,
    /// `pthread` keys of the program and their destructor.
    pub keys: std::sync::Mutex<Vec<(libc::pthread_key_t, usize)>>,
    pointers: Table<crate::ffi::Pointers>,
    /// False with `KAO_NO_OPT=1`, or for a complete trace.
    optimize: bool,
    /// Calls and loop turns before optimizing.
    hot: (u32, u32),
    /// The program can be reloaded: its code is not inlined in the callers, and a translation
    /// error becomes a panic instead of stopping the machine.
    pub live: bool,
    /// An error of the machine in a thread stops the program, even if it can be reloaded: tests would wait for the thread.
    pub strict: Cell<bool>,
    /// Translated ahead of time, without the C libraries: a failure must not be recorded.
    pub(crate) preparing: Cell<bool>,
    /// C symbols looked up in vain during that time.
    lacking: Cell<u32>,
    /// See `prepare`: what the code does with `dyn`, noted from the first preparation on.
    pub(crate) noting: Cell<bool>,
    pub(crate) virtuals: Table<crate::prepare::Virtuals<'db>>,
    /// Number of reloads and cleanups: each thread then clears its solver cache.
    pub version: Cell<u32>,
    /// What runs before `main`, for this version and this crate (see `startup`).
    pub(crate) startup: Table<Option<((u32, Crate), Vec<hir_def::StaticId>)>>,
    /// Initial state of the statics, to run `main` again.
    initial: Table<Vec<(*mut u8, Box<[u8]>)>>,
    /// C libraries of the project.
    pub libs: crate::libs::Libs,
    /// Dependencies run natively.
    pub bridge: Option<Box<crate::bridge::Bridge<'db>>>,
    /// Thread that runs `main`, and number of other threads of the program.
    pub main_thread: std::sync::Mutex<Option<std::thread::ThreadId>>,
    pub threads: std::sync::atomic::AtomicUsize,
    /// Optimizations requested, and their total duration.
    pub optimized: Cell<(u32, std::time::Duration)>,
    /// Calls and loop turns of the optimized code before compiling; `KAO_NO_JIT=1` forbids it.
    jit_after: u32,
    /// Waits for each compilation: for the tests.
    jit_wait: bool,
    pub compiled: Cell<u32>,
    busy: Table<Vec<&'db Entry<'db>>>,
    /// Constants being evaluated.
    evaluating: Table<Vec<Inst<'db>>>,
    /// `KAO_TRACE=1`: writes each function entry to the standard error.
    trace: bool,
    /// Instructions executed by `count`.
    ops: Cell<Option<u64>>,
    /// Changes when a virtual method may have a new target.
    pub epoch: Cell<u64>,
    /// See `reload`.
    pub known: Table<crate::reload::Known<'db>>,
    /// Locations given to `#[track_caller]` calls, filled in at the first read.
    pub locations: Table<HashMap<(InferBodyId<'db>, ExprId), *mut u8>>,
    pub tracked: Table<HashMap<FunctionId, bool>>,
    pub(crate) deps: Table<crate::depend::Deps<'db>>,
    /// Bodies kept from another version of the project: rust-analyzer has not looked at them again yet.
    pub(crate) unseen: Cell<bool>,
    /// Functions translated at their first call.
    pub translated: std::sync::atomic::AtomicUsize,
    /// See `memory`.
    pub economy: Option<crate::memory::Economy>,
}
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
pub enum Key<'db> {
    Item(InferBodyId<'db>),
    Closure(hir_ty::db::InternedClosureId<'db>),
    Inline(InferBodyId<'db>, ExprId, bool),
}

struct Frame<'db> {
    code: &'db Code<'db>,
    base: *mut u8,
    sp: usize,
    ret: *mut u8,
    next: u32,
    unwind: u32,
    catch: Option<(*const u8, usize)>,
}

fn layout(n: usize, a: usize) -> std::alloc::Layout {
    std::alloc::Layout::from_size_align(n.max(1), a.max(1)).unwrap()
}

impl<'db> Machine<'db> {
    pub fn new(db: &'db dyn HirDatabase, krate: Crate) -> Box<Self> {
        Box::new(Machine {
            cx: Cx::new(db, Cx::env_empty(krate), false),
            entries: Default::default(),
            bodies: Default::default(),
            libs: Default::default(),
            constants: Default::default(),
            vtables: Default::default(),
            bytes: Default::default(),
            type_ids: Default::default(),
            world: Default::default(),
            stopping: Default::default(),
            keys: Default::default(),
            pointers: Default::default(),
            optimize: std::env::var_os("KAO_NO_OPT").is_none() && std::env::var_os("KAO_TRACE").is_none(),
            hot: (HOT_CALL, HOT_LOOP),
            live: false,
            strict: Default::default(),
            preparing: Default::default(),
            lacking: Default::default(),
            noting: Default::default(),
            virtuals: Default::default(),
            version: Default::default(),
            startup: Default::default(),
            initial: Default::default(),
            known: Default::default(),
            epoch: Default::default(),
            bridge: None,
            main_thread: Default::default(),
            threads: Default::default(),
            optimized: Default::default(),
            jit_after: if std::env::var_os("KAO_NO_JIT").is_some() { u32::MAX } else { HOT_JIT },
            jit_wait: false,
            compiled: Default::default(),
            busy: Default::default(),
            evaluating: Default::default(),
            trace: std::env::var_os("KAO_TRACE").is_some(),
            ops: Cell::new(None),
            locations: Default::default(),
            tracked: Default::default(),
            translated: Default::default(),
            economy: None,
            deps: Default::default(),
            unseen: Cell::new(false),
        })
    }
    /// Optimizes from the second call or loop turn on: used to test the optimizer.
    pub fn eager(mut self: Box<Self>) -> Box<Self> {
        self.hot = (1, 1);
        if self.jit_after != u32::MAX {
            self.jit_after = 1;
            self.jit_wait = true;
        }
        self
    }
    /// Allows reloading and successive runs.
    pub fn live(mut self: Box<Self>) -> Box<Self> {
        self.live = true;
        self
    }
    /// Gives access to the C libraries that this project compiles or asks for (see `libs`).
    pub fn with_libs(mut self: Box<Self>, project: &std::path::Path) -> Box<Self> {
        self.libs = crate::libs::Libs::of(project);
        self
    }
    /// Runs the named dependencies natively (see `bridge`).
    pub fn with_natives(
        mut self: Box<Self>,
        project: &std::path::Path,
        bin: &str,
        natives: &[String],
    ) -> Res<Box<Self>> {
        if !natives.is_empty() {
            self.bridge =
                Some(hir_ty::attach_db(self.cx.db, || crate::bridge::Bridge::open(&self, project, bin, natives))?);
        }
        Ok(self)
    }
    /// Runs a function without parameters and returns the bytes of its result. Also waits for the detached
    /// threads it leaves: the caller can then use the database, which cannot be shared.
    pub fn run(&self, f: FunctionId) -> Result<Vec<u8>, Fault> {
        let r = self.inside(|| self.run_alone(f));
        while self.threads.load(std::sync::atomic::Ordering::SeqCst) != 0 {
            std::thread::sleep(std::time::Duration::from_micros(50));
        }
        r
    }
    fn run_alone(&self, f: FunctionId) -> Result<Vec<u8>, Fault> {
        let (e, code) = self.locked(|| {
            let e = self.entry(Inst::Fn(f, GenericArgs::empty()));
            self.code(e).map(|c| (e, c))
        })?;
        let l = layout(code.ret, code.align);
        let p = unsafe { std::alloc::alloc_zeroed(l) };
        let r = self.exec(e, &[], p);
        let v = unsafe { std::slice::from_raw_parts(p, code.ret).to_vec() };
        unsafe { std::alloc::dealloc(p, l) };
        r.map(|()| v)
    }
    /// Runs a `main` as a binary would, through `std::rt::lang_start`. Returns the exit code.
    pub fn main(&self, f: FunctionId, args: &[std::ffi::CString]) -> Result<i32, Fault> {
        crate::sync::guard_fork(&self.world);
        self.inside(|| {
            let (start, main) = self.locked(|| {
                let start = crate::find::function(self.cx.db, base_db::LangCrateOrigin::Std, &["rt", "lang_start"])
                    .ok_or_else(|| "lang_start not found".to_owned())?;
                let ret = self.cx.norm(
                    self.cx
                        .open(
                            self.cx
                                .db
                                .callable_item_signature(hir_def::CallableDefId::FunctionId(f))
                                .instantiate_identity()
                                .skip_norm_wip(),
                        )
                        .output(),
                );
                let main = self.pointer(self.entry(Inst::Fn(f, GenericArgs::empty())), || {
                    crate::ffi::Sig::new(&self.cx, &[], ret, true)
                });
                Ok::<_, String>((self.entry(Inst::Fn(start, GenericArgs::new_from_slice(&[ret.into()]))), main))
            })?;
            let argv: Vec<*const std::ffi::c_char> =
                args.iter().map(|a| a.as_ptr()).chain([std::ptr::null()]).collect();
            let (argc, argv, sigpipe, mut code) = (args.len(), argv.as_ptr(), 0u8, 0isize);
            let a = [
                &raw const main as *const u8,
                &raw const argc as *const u8,
                &raw const argv as *const u8,
                &raw const sigpipe,
            ];
            *self.main_thread.lock().unwrap() = Some(std::thread::current().id());
            let ran = self
                .start_up(HasModule::krate(&f, self.cx.db), (args.len() as i32, argv))
                .and_then(|()| self.exec(start, &a, &raw mut code as *mut u8));
            match ran {
                Err(Fault::Exit(c)) => code = c as isize,
                r => r?,
            }
            self.outside(|| self.finish_thread());
            Ok(code as i32)
        })
    }
    /// Puts the statics back in their initial state, before running `main` again. False if other threads of the
    /// program are still running: the statics belong to them.
    pub fn rewind(&self) -> bool {
        if self.threads.load(std::sync::atomic::Ordering::SeqCst) != 0 {
            return false;
        }
        self.locked(|| {
            for (p, b) in self.initial.borrow().iter() {
                unsafe {
                    std::ptr::copy_nonoverlapping(b.as_ptr(), *p, b.len());
                }
            }
        });
        for (k, _) in self.keys.lock().unwrap().drain(..) {
            unsafe {
                libc::pthread_key_delete(k);
            }
        }
        true
    }
    /// Number of instructions executed by `f`.
    pub fn count(&self, f: FunctionId) -> Result<u64, Fault> {
        self.ops.set(Some(0));
        let r = self.run(f);
        let n = self.ops.take().unwrap_or(0);
        r.map(|_| n)
    }
    /// IL of a function, for inspection.
    pub fn dump(&self, f: FunctionId) -> String {
        match &*self.body(Key::Item(DefWithBodyId::FunctionId(f).into())) {
            Ok(b) => format!("{b:?}"),
            Err(e) => e.clone(),
        }
    }

    pub fn entry(&self, i: Inst<'db>) -> &'db Entry<'db> {
        self.cx.rec.push(|| crate::depend::Raw::Inst(i));
        self.slot(i)
    }
    pub(crate) fn slot(&self, i: Inst<'db>) -> &'db Entry<'db> {
        self.entries.borrow_mut().entry(i).or_insert_with(|| Box::leak(Box::new(Entry::new(i))))
    }
    pub fn body(&self, k: Key<'db>) -> Rc<Res<Body<'db>>> {
        if let Some(b) = self.bodies.borrow().get(&k) {
            return b.clone();
        }
        let root = match k {
            Key::Item(o) => Root::Item(o),
            Key::Closure(c) => Root::Closure(c),
            Key::Inline(o, e, r) => Root::Inline(o, e, r),
        };
        let mut b = lower::lower(self.cx.db, &root);
        if let Ok(b) = &mut b {
            b.shrink();
        }
        let b = Rc::new(b);
        self.bodies.borrow_mut().insert(k, b.clone());
        b
    }
    /// Function of a library. Its IL is of no use once translated, if it is not generic: a reload compares only the bodies of
    /// the workspace, and `body` can compute it again.
    fn is_foreign(&self, k: Key<'db>) -> bool {
        let Key::Item(InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f))) = k else { return false };
        !f.krate(self.cx.db).data(self.cx.db).origin.is_local()
    }
    pub fn code(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        if let Some(c) = e.code.get() {
            return Ok(c);
        }
        // Another thread may have translated it while waiting for the lock.
        self.locked(|| e.code.get().map_or_else(|| self.translate(e), Ok))
    }
    fn translate(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        let (r, raw) = self.cx.rec.during(|| self.translate_alone(e));
        if r.is_ok() {
            self.note(e, raw);
        }
        r
    }
    fn translate_alone(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        let (name, lacking) = (self.name(&e.inst), self.lacking.get());
        let ctx = |m: String| format!("{m} [in {name}]");
        let c = match shims::body(&self.cx, &e.inst).map_err(ctx)? {
            Some(b) => generate(self, e.inst, &b, GenericArgs::empty(), name.clone()),
            None => {
                if let Inst::Poll(c, m, a) = e.inst {
                    let c = self.cx.coroutine(c, m).map_err(ctx)?;
                    generate(self, e.inst, &c.poll, a, name.clone())
                } else if let Inst::Drop(t) = e.inst
                    && let Some((c, m, a)) = crate::coroutine::of(t)
                {
                    let c = self.cx.coroutine(c, m).map_err(ctx)?;
                    generate(self, e.inst, &c.drop, a, name.clone())
                } else {
                    let (k, ga) = match e.inst {
                        Inst::Fn(f, a) => (Key::Item(DefWithBodyId::FunctionId(f).into()), a),
                        Inst::Closure(c, a) => (Key::Closure(c), a),
                        Inst::Const(c, a) => (Key::Item(DefWithBodyId::ConstId(c).into()), a),
                        Inst::Static(s) => (Key::Item(DefWithBodyId::StaticId(s).into()), GenericArgs::empty()),
                        Inst::Inline(o, x, r, a) => (Key::Inline(o, x, r), a),
                        _ => unreachable!(),
                    };
                    match &*self.body(k) {
                        Ok(b) => generate(self, e.inst, b, ga, name.clone()),
                        Err(m) => Err(m.clone()),
                    }
                    .inspect(|_| {
                        if ga.is_empty() && self.is_foreign(k) {
                            self.bodies.borrow_mut().remove(&k);
                        }
                    })
                }
            }
        }
        .map_err(ctx)?;
        // This code contains a failure that the session, which has the libraries, will not have.
        if self.lacking.get() != lacking {
            return Err(format!("{name}: C libraries not loaded yet"));
        }
        let mut c = c;
        c.shrink();
        let c: &'db Code<'db> = Box::leak(Box::new(c));
        c.entry.set(Some(e));
        e.code.set(Some(c));
        Ok(c)
    }
    /// Like `code`, optimizing the functions that are often called.
    #[inline(always)]
    fn warm(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        let Some(c) = e.code.get() else { return self.first(e) };
        if c.opt.is_some() {
            if self.jit_after != u32::MAX
                && c.hits.tick() > self.jit_after
                && let Some(n) = self.compile(c)
            {
                return Ok(n);
            }
            return Ok(c);
        }
        Ok(if c.hits.tick() > self.hot.0 {
            c.hits.set(0);
            self.speed_up(e, c)
        } else {
            c
        })
    }
    /// First call: in a reloadable program, a function that cannot be translated panics.
    #[cold]
    fn first(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        self.relieve(self.thread());
        self.locked(|| self.first_alone(e))
    }
    fn first_alone(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        match self.code(e) {
            Err(m) if self.live && !self.preparing.get() => {
                let c: &'db Code<'db> = Box::leak(Box::new(Code::trap(self.name(&e.inst), m)));
                c.entry.set(Some(e));
                e.code.set(Some(c));
                Ok(c)
            }
            r => {
                if let Some(b) = &self.bridge
                    && r.is_ok()
                {
                    b.reuse(self, e);
                    return Ok(e.code.get().unwrap());
                }
                r
            }
        }
    }
    /// Asks for the machine code of an optimized function, or takes it if it is ready.
    #[cold]
    fn compile(&self, c: &'db Code<'db>) -> Option<&'db Code<'db>> {
        // Next look soon.
        c.hits.set(self.jit_after.saturating_sub(100));
        // Another frame may already have taken the machine code. Without the lock: this keeps happening as long as the
        // interpreter calls this code.
        if !c.settled.get() {
            self.locked(|| self.compile_alone(c));
        }
        if c.stale.get() { None } else { c.machine.get() }
    }
    pub(crate) fn compile_alone(&self, c: &'db Code<'db>) {
        if c.stale.get() || c.settled.get() {
            return;
        }
        let mut j = c.jit.borrow_mut();
        if let Jit::No = *j {
            match crate::jit::build(c, self.world.asked(), self.epoch.as_ptr() as usize) {
                Some(p) => *j = Jit::Pending(Box::new(p)),
                None => return c.settled.set(true),
            }
        }
        let Jit::Pending(p) = &*j else { return };
        // Before `take`: an answer that arrives in between is for the next time.
        let finished = p.finished();
        let Some(n) = p.take(self.jit_wait) else {
            return if finished {
                c.settled.set(true);
            };
        };
        *j = Jit::No;
        let Some(e) = c.entry.get() else { return c.settled.set(true) };
        n.entry.set(Some(e));
        // Can be called directly, if the arguments are where its callers have always put them.
        if e.shape.get().is_none_or(|s| s == n.shape()) {
            e.fix(&n);
            if let Some(Op::Jit { f, .. }) = n.ops.first() {
                n.addr.set(*f);
            }
        }
        let n: &'db Code<'db> = Box::leak(Box::new(n));
        self.compiled.set(self.compiled.get() + 1);
        e.code.set(Some(n));
        // In this order: whoever sees `settled` also sees the code.
        c.machine.set(Some(n));
        c.settled.set(true);
    }
    /// Optimizes a function, after those it calls and that have already been used.
    #[cold]
    pub(crate) fn speed_up(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> &'db Code<'db> {
        if self.optimize && !c.stale.get() { self.locked(|| self.speed_up_alone(e, c)) } else { c }
    }
    fn speed_up_alone(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> &'db Code<'db> {
        if !self.optimize || c.stale.get() {
            return c;
        }
        if let Some(b) = &self.bridge {
            b.ask(self, e);
        }
        // Already done, by a call or from another frame.
        if let Some(n) = e.code.get()
            && n.opt.is_some()
        {
            return n;
        }
        let start = std::time::Instant::now();
        let nested = self.busy.borrow().len();
        self.busy.borrow_mut().push(e);
        let mut ir = opt::build(c);
        for f in ir.calls() {
            let Some(k) = f.code.get() else { continue };
            if k.opt.is_none() && k.ops.len() < 400 && !self.busy.borrow().iter().any(|b| std::ptr::eq(*b, f)) {
                self.speed_up(f, k);
            }
        }
        self.busy.borrow_mut().pop();
        // `KAO_OPT_MAX=n`: stops after n functions, to isolate a defect of the optimizer.
        if let Some(max) = std::env::var("KAO_OPT_MAX").ok().and_then(|v| v.parse::<usize>().ok()) {
            static DONE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = DONE.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
            if n > max {
                return c;
            }
            if n == max {
                eprintln!("last optimized: {}", c.name);
            }
        }
        ir.inline(&|e| self.editable(&e.inst));
        ir.optimize(c.ret);
        let n: &'db Code<'db> = {
            let mut n = ir.emit(c);
            n.shrink();
            Box::leak(Box::new(n))
        };
        // `KAO_CODE=name`: code before and after optimization.
        if std::env::var("KAO_CODE").is_ok_and(|v| v == c.name) {
            for (title, c) in [("base", c), ("optimized", n)] {
                eprintln!("== {} ({title}), frame {}", c.name, c.frame);
                for (i, op) in c.ops.iter().enumerate() {
                    eprintln!("{i:>4}  {op:?}");
                }
            }
        }
        if nested == 0 {
            let (n, t) = self.optimized.get();
            self.optimized.set((n + 1, t + start.elapsed()));
        }
        n.entry.set(Some(e));
        e.code.set(Some(n));
        n
    }
    pub fn owner_name(&self, o: InferBodyId<'db>) -> String {
        self.cx.owner_name(o)
    }
    pub fn name(&self, i: &Inst<'db>) -> String {
        match i {
            Inst::Fn(f, _) => FunctionSignature::of(self.cx.db, *f).name.as_str().to_owned(),
            Inst::Closure(..) => "{closure}".into(),
            Inst::Poll(c, ..) => format!("{}::{{async}}", self.owner_name(c.loc(self.cx.db).owner)),
            Inst::Const(c, _) => self.owner_name(DefWithBodyId::ConstId(*c).into()),
            Inst::Inline(o, ..) => format!("constant of {}", self.owner_name(*o)),
            Inst::Static(_) => "{static}".into(),
            Inst::StartPanic => "__rust_start_panic".into(),
            Inst::Drop(t) => format!("drop<{t:?}>"),
            Inst::Ctor(..) => "{constructor}".into(),
            Inst::CallShim { .. } | Inst::ClosurePtr(_) => "{call}".into(),
            Inst::Derive(k, _, t, _) => format!("{k:?}<{t:?}>"),
        }
    }
    pub fn tracked(&self, f: FunctionId) -> bool {
        *self.tracked.borrow_mut().entry(f).or_insert_with(|| crate::find::is_track_caller(self.cx.db, f))
    }
    /// Place reserved for the location of an expression, after its origin: (owner, expression).
    pub fn location(&self, owner: InferBodyId<'db>, e: ExprId) -> *const u8 {
        *self.locations.borrow_mut().entry((owner, e)).or_insert_with(|| {
            Box::leak(Box::new(Location { file: std::ptr::null(), len: 0, line: 0, col: 0, owner, expr: e }))
                as *mut Location<'_> as *mut u8
        })
    }
    /// Writes `&'static Location` in `d`.
    pub fn fill_location(&self, a: *const u8, d: *mut u8) -> Res<()> {
        static NOWHERE: Unknown = Unknown { file: "<unknown>", line: 0, col: 0 };
        unsafe {
            let p = *(a as *const *mut Location<'db>);
            if p.is_null() {
                *(d as *mut *const Unknown) = &NOWHERE;
                return Ok(());
            }
            // The name is written last: if it is there, so is the rest.
            let ready = &*((&raw const (*p).file) as *const crate::sync::Shared<usize>);
            if ready.get() == 0 {
                self.locked(|| {
                    if ready.get() != 0 {
                        return;
                    }
                    let (file, line, col) = self.position((*p).owner, (*p).expr).unwrap_or(("<unknown>".into(), 0, 0));
                    ((*p).len, (*p).line, (*p).col) = (file.len(), line, col);
                    ready.set(self.leak(file.as_bytes()) as usize);
                });
            }
            *(d as *mut *mut Location<'db>) = p;
        }
        Ok(())
    }
    /// Gives the locations already read the real name of their file. No program must be running.
    pub fn relocate(&self) {
        self.locked(|| self.relocate_alone());
    }
    fn relocate_alone(&self) {
        for p in self.locations.borrow().values() {
            let p = *p as *mut Location<'db>;
            unsafe {
                if (*p).file.is_null() {
                    continue;
                }
                let old = std::str::from_utf8_unchecked(std::slice::from_raw_parts((*p).file, (*p).len));
                let new = hir_expand::real(old.as_ref()).to_string_lossy().into_owned();
                if new != old {
                    ((*p).file, (*p).len) = (self.leak(new.as_bytes()), new.len());
                }
            }
        }
    }
    /// Forgets the locations already read: they will be computed again in the new sources. No program must be running.
    pub(crate) fn unlocate(&self) {
        for p in self.locations.borrow().values() {
            unsafe {
                (*(*p as *mut Location<'db>)).file = std::ptr::null();
            }
        }
    }
    /// Recomputes in place the locations already read of the moved bodies, and freezes those of the replaced bodies.
    pub fn move_locations(
        &self,
        moved: &std::collections::HashSet<InferBodyId<'db>>,
        changed: &std::collections::HashSet<InferBodyId<'db>>,
    ) {
        self.locations.borrow_mut().retain(|(o, _), p| unsafe {
            if !moved.contains(o) {
                return true;
            }
            let p = *p as *mut Location<'db>;
            if changed.contains(o) {
                if (*p).file.is_null() {
                    let f = "<old version>";
                    ((*p).file, (*p).len) = (f.as_ptr(), f.len());
                }
                return false;
            }
            if !(*p).file.is_null()
                && let Some((_, line, col)) = self.position(*o, (*p).expr)
            {
                ((*p).line, (*p).col) = (line, col);
            }
            true
        });
    }
    /// File, line and column of an expression; for a macro, those of its call.
    fn position(&self, owner: InferBodyId<'db>, e: ExprId) -> Option<(String, u32, u32)> {
        let db = self.cx.db;
        let InferBodyId::DefWithBodyId(id) = owner else { return None };
        let (_, map) = hir_def::expr_store::Body::with_source_map(db, id);
        let src = map.expr_syntax(e).ok()?;
        let range = src.map(|p| p.text_range());
        let (file, start) = match range.original_node_file_range_rooted_opt(db) {
            Some(at) => (at.file_id, at.range.start().into()),
            None => {
                let call = range.file_id.macro_file()?;
                let inner = call.expansion_span_map(db).span_at(range.value.start()).ctx.outer_expn(db);
                hir_expand::builtin::call_place(db, inner.map_or(call, Into::into))
            }
        };
        let file = file.file_id(db);
        let text = db.file_text(file).text(db);
        let before = &text[..start];
        let path = db
            .source_root(db.file_source_root(file).source_root_id(db))
            .source_root(db)
            .path_for_file(&file)?
            .to_string();
        let line = before.bytes().filter(|b| *b == b'\n').count() as u32 + 1;
        Some((
            hir_expand::real(path.as_ref()).to_string_lossy().into_owned(),
            line,
            before.rsplit('\n').next()?.chars().count() as u32 + 1,
        ))
    }
    /// Evaluates a constant only once; its address no longer changes.
    pub fn constant(&self, i: Inst<'db>) -> Res<*mut u8> {
        self.cx.rec.push(|| crate::depend::Raw::Value(i));
        self.locked(|| {
            let known = self.constants.borrow().get(&i).copied();
            known.map_or_else(|| self.evaluate(i), Ok)
        })
    }
    fn evaluate(&self, i: Inst<'db>) -> Res<*mut u8> {
        // A badly resolved constant would ask for itself endlessly.
        if self.evaluating.borrow().contains(&i) {
            return Err(format!("constant {} depends on itself", self.constant_name(&i)));
        }
        self.evaluating.borrow_mut().push(i);
        let r = self.evaluate_alone(i);
        self.evaluating.borrow_mut().pop();
        r
    }
    fn constant_name(&self, i: &Inst<'db>) -> String {
        match i {
            Inst::Const(c, a) => format!(
                "{}{a:?}",
                hir_def::signatures::ConstSignature::of(self.cx.db, *c).name.as_ref().map_or("_", |n| n.as_str())
            ),
            i => self.name(i),
        }
    }
    fn evaluate_alone(&self, i: Inst<'db>) -> Res<*mut u8> {
        let e = self.entry(i);
        // A static has its address before being translated: its body can contain it, or name another static that does.
        let early = if let Inst::Static(s) = i {
            let b = self.body(Key::Item(DefWithBodyId::StaticId(s).into()));
            let l = self.cx.layout(b.as_ref().as_ref().map_err(Clone::clone)?.locals[RET as usize])?;
            let p =
                unsafe { std::alloc::alloc_zeroed(layout(l.size.bytes_usize(), (l.align.bytes() as usize).max(16))) };
            self.constants.borrow_mut().insert(i, p);
            Some(p)
        } else {
            None
        };
        let r = self.fill(i, e, early);
        if r.is_err() && early.is_some() {
            self.constants.borrow_mut().remove(&i);
        }
        r
    }
    fn fill(&self, i: Inst<'db>, e: &'db Entry<'db>, early: Option<*mut u8>) -> Res<*mut u8> {
        let c = self.code(e)?;
        let p = early.unwrap_or_else(|| unsafe { std::alloc::alloc_zeroed(layout(c.ret, c.align)) });
        let frame = c.keep.then(|| unsafe { std::alloc::alloc_zeroed(layout(c.frame, c.align)) });
        self.exec_in(e, &[], p, frame).map_err(|f| match f {
            Fault::Panic(m) => format!("panic in a constant: {m}"),
            Fault::Error(m) => m,
            Fault::Exit(_) => "exit during a constant".into(),
        })?;
        if self.live
            && let Inst::Static(_) = i
        {
            self.initial.borrow_mut().push((p, unsafe { std::slice::from_raw_parts(p, c.ret) }.into()));
        }
        self.constants.borrow_mut().insert(i, p);
        Ok(p)
    }
    pub fn vtable(&self, t: Ty<'db>) -> Res<*const VTable<'db>> {
        self.cx.rec.push(|| crate::depend::Raw::Ty(t));
        if let Some(v) = self.vtables.borrow().get(&t) {
            return Ok(*v);
        }
        let l = self.cx.layout(t)?;
        let drop = if self.cx.needs_drop(t) {
            let p = self.cx.mk_ptr(t);
            self.pointer(self.entry(Inst::Drop(t)), || crate::ffi::Sig::new(&self.cx, &[p], self.cx.unit(), true))
        } else {
            0
        };
        let v: *const VTable<'db> = Box::leak(Box::new(VTable {
            drop,
            size: l.size.bytes_usize(),
            align: l.align.bytes() as usize,
            ty: t,
            old: Cell::new(None),
        }));
        self.vtables.borrow_mut().insert(t, v);
        Ok(v)
    }
    /// Code address that calls `e`, usable by compiled code.
    pub fn pointer(&self, e: &'db Entry<'db>, sig: impl FnOnce() -> Res<crate::ffi::Sig>) -> usize {
        self.pointers.borrow_mut().get(Handle::new(self), e, sig)
    }
    /// Keeps the first error of a callback, returned when the native code returns.
    pub fn fail(&self, f: Fault) {
        let failed = &self.thread().failed;
        let old = failed.take();
        failed.set(Some(old.unwrap_or(f)));
    }
    /// The program uses C compiled with it.
    pub fn uses_c(&self) -> bool {
        self.locked(|| self.libs.used())
    }
    /// Address of a function of an `extern` block.
    pub fn extern_fn(&self, f: FunctionId) -> Res<usize> {
        let db = self.cx.db;
        let name = crate::find::symbol(db, f, FunctionSignature::of(db, f).name.as_str());
        // `std` is read with `cfg(miri)` and asks Miri for its stack: without frames, it calls it "unsupported".
        extern "C" fn no_frames(_: u64) -> usize {
            0
        }
        extern "C" fn no_frame(_: u64, _: *mut *mut ()) {}
        match name.as_str() {
            "miri_backtrace_size" => return Ok(no_frames as *const () as usize),
            "miri_get_backtrace" => return Ok(no_frame as *const () as usize),
            _ => {}
        }
        self.c_symbol(&name, || crate::find::links(db, f.lookup(db).container, f.krate(db)))?
            .ok_or_else(|| format!("native function {name} not found"))
    }
    fn c_symbol(&self, name: &str, link: impl FnOnce() -> Vec<crate::libs::Lib>) -> Res<Option<usize>> {
        let r = self.libs.find(name, link);
        // In a base, which does not know yet for which project.
        if self.preparing.get() && !self.libs.has_project() && !matches!(r, Ok(Some(_))) {
            self.lacking.set(self.lacking.get() + 1);
        }
        r
    }
    /// Static of an `extern` block.
    pub fn extern_static(&self, s: hir_def::StaticId) -> Res<*mut u8> {
        let i = crate::find::static_info(self.cx.db, s);
        // Weak linkage: the static contains the address of the symbol, or zero.
        let p = if i.symbol == "__cxa_thread_atexit_impl" {
            Some(crate::sync::at_thread_exit as *const () as usize)
        } else if i.weak {
            crate::ffi::symbol(&i.symbol)
        } else {
            self.c_symbol(&i.symbol, || {
                crate::find::links(self.cx.db, s.lookup(self.cx.db).container, s.krate(self.cx.db))
            })?
        };
        if i.weak {
            return Ok(Box::leak(Box::new(p.unwrap_or(0))) as *mut usize as *mut u8);
        }
        p.map(|p| p as *mut u8).ok_or_else(|| format!("symbol {} not found", i.symbol))
    }
    pub fn type_id(&self, t: Ty<'db>) -> usize {
        let t = self.cx.identity(t);
        self.cx.rec.push(|| crate::depend::Raw::Ty(t));
        *self.type_ids.borrow_mut().entry(t).or_insert_with(|| Box::leak(Box::new(0u64)) as *const u64 as usize)
    }
    pub fn leak(&self, b: &[u8]) -> *const u8 {
        *self
            .bytes
            .borrow_mut()
            .entry(b.into())
            .or_insert_with(|| Box::leak::<'static>(b.to_vec().into_boxed_slice()).as_ptr())
    }

    fn push(&self, t: &Thread, code: &'db Code<'db>) -> Result<*mut u8, Fault> {
        let at = t.sp.get().next_multiple_of(code.align);
        if at + code.frame > t.end {
            return Err(Fault::Error("stack exhausted".into()));
        }
        t.sp.set(at + code.frame);
        Ok(at as *mut u8)
    }

    /// Runs `e` until it returns, without recursion of the host for interpreted calls.
    pub fn exec(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8) -> Result<(), Fault> {
        self.exec_in(e, args, ret, None)
    }
    /// `frame`: frame to use instead of the stack, for temporaries that outlive the call.
    fn exec_in(
        &self,
        e: &'db Entry<'db>,
        args: &[*const u8],
        ret: *mut u8,
        frame: Option<*mut u8>,
    ) -> Result<(), Fault> {
        let t = self.thread();
        let sp0 = t.sp.get();
        // Two versions of the loop: counting costs nothing when it is absent.
        let r = if self.ops.get().is_some() {
            self.exec_inner::<true>(e, args, ret, frame)
        } else {
            self.exec_inner::<false>(e, args, ret, frame)
        };
        t.sp.set(sp0);
        r
    }
    fn exec_inner<const COUNT: bool>(
        &self,
        e: &'db Entry<'db>,
        args: &[*const u8],
        ret: *mut u8,
        frame: Option<*mut u8>,
    ) -> Result<(), Fault> {
        unsafe {
            let mut frames: Vec<Frame<'db>> = vec![];
            let mut code = if frame.is_some() { self.code(e)? } else { self.warm(e)? };
            let t = self.thread();
            let mut sp = t.sp.get();
            let mut base = match frame {
                Some(f) => f,
                None => self.push(t, code)?,
            };
            let mut out = ret;
            for (a, (o, n)) in args.iter().zip(&code.args) {
                std::ptr::copy(*a, base.add(*o as usize), *n);
            }
            for (o, _) in code.args.iter().skip(args.len()) {
                *(base.add(*o as usize) as *mut usize) = 0;
            }
            let mut pc = 0usize;
            let mut payload = [0usize; 2];
            // Enters a function; `$fill` writes the arguments in the new frame.
            macro_rules! enter { ($e:expr, $d:expr, $next:expr, $unwind:expr, $catch:expr, |$nb:ident, $nc:ident| $fill:block) => {{
                let $nc = self.warm($e).map_err(|m| self.trace(m, code, &frames))?;
                if self.world.contended() { self.pause(); }
                if self.trace { crate::last::call(frames.len(), &$nc.name); }
                let dest = $d;
                let old = t.sp.get();
                let $nb = self.push(t, $nc)?;
                $fill
                frames.push(Frame { code, base, sp, ret: out, next: $next, unwind: $unwind, catch: $catch });
                code = $nc; base = $nb; sp = old; out = dest; pc = 0;
            }} }
            macro_rules! raise {
                ($u:expr) => {{
                    let mut u: u32 = $u;
                    loop {
                        if u != NONE {
                            pc = u as usize;
                            break;
                        }
                        let Some(f) = frames.pop() else {
                            t.unwound.set(payload);
                            return Err(Fault::Panic(payload_text(self, payload)));
                        };
                        t.sp.set(sp);
                        code = f.code;
                        base = f.base;
                        sp = f.sp;
                        out = f.ret;
                        u = f.unwind;
                        if let Some((data, catch)) = f.catch {
                            // `catch_unwind`: the caller is notified through its catch function.
                            let payload = Box::into_raw(Box::new(payload)) as *mut u8;
                            let Some(e) = crate::ffi::entry_of(catch) else {
                                return Err(Fault::Error("native catch".into()));
                            };
                            static mut VOID: [u8; 16] = [0; 16];
                            enter!(e, (&raw mut VOID) as *mut u8, f.next, NONE, None, |nb, nc| {
                                *(nb.add(nc.args[0].0 as usize) as *mut *const u8) = data;
                                *(nb.add(nc.args[1].0 as usize) as *mut *mut u8) = payload;
                            });
                            break;
                        }
                    }
                }};
            }
            macro_rules! leave {
                () => {{
                    std::ptr::copy(base, out, code.ret);
                    let Some(f) = frames.pop() else { return Ok(()) };
                    if f.catch.is_some() {
                        (out as *mut u32).write_unaligned(0);
                    }
                    t.sp.set(sp);
                    code = f.code;
                    base = f.base;
                    sp = f.sp;
                    out = f.ret;
                    pc = f.next as usize;
                }};
            }
            // Arguments of an ordinary call.
            macro_rules! fill {
                ($args:expr, $nb:ident, $nc:ident) => {{
                    let args_len = $args.len();
                    for (v, (o, n)) in $args.iter().zip(&$nc.args) {
                        let mut c = 0;
                        std::ptr::copy(src(v, base, &mut c), $nb.add(*o as usize), *n);
                    }
                    // Location of the caller unknown through a pointer or a virtual table: nothing else can be missing.
                    debug_assert!($nc.args.len() <= args_len + 1);
                    for (o, _) in $nc.args.iter().skip(args_len) {
                        *($nb.add(*o as usize) as *mut usize) = 0;
                    }
                }};
            }
            loop {
                debug_assert!(pc < code.ops.len());
                // Jumps always target the start of a block, and each block ends with a jump.
                let op = code.ops.get_unchecked(pc);
                pc += 1;
                if COUNT {
                    self.ops.set(self.ops.get().map(|n| n + 1));
                }
                match op {
                    Op::Jump(t) => pc = *t as usize,
                    Op::Yield => {
                        if self.world.contended() {
                            self.pause();
                        }
                    }
                    Op::Loop(to) => {
                        pc = *to as usize;
                        if self.world.contended() {
                            self.pause();
                        }
                        if code.hits.tick() > self.hot.1 {
                            code.hits.set(0);
                            // The new frame extends the old one: the registers stay in place.
                            let new = self.speed_up(code.entry.get().unwrap(), code);
                            let start = base as usize;
                            if let Some((_, to)) = new.osr.iter().find(|r| r.0 == *to)
                                && start >= t.stack as usize
                                && start + new.frame <= t.end
                            {
                                code = new;
                                pc = *to as usize;
                                t.sp.set(start + new.frame);
                            }
                        }
                    }
                    Op::Fast { f, k } => {
                        f(base, k);
                        // Fast operations often follow each other: no need to go through the dispatch again.
                        while let Op::Fast { f, k } = code.ops.get_unchecked(pc) {
                            pc += 1;
                            if COUNT {
                                self.ops.set(self.ops.get().map(|n| n + 1));
                            }
                            f(base, k);
                        }
                    }
                    Op::FastBr { f, k, yes, no } => pc = if f(base, k) { *yes } else { *no } as usize,
                    Op::FastOv { f, k, fail } => {
                        if f(base, k) {
                            pc = *fail as usize;
                        }
                    }
                    Op::FastAssert { f, k, expected, fail } => {
                        if f(base, k) != *expected {
                            pc = *fail as usize;
                        }
                    }
                    Op::Switch { a, t, cases, other } => {
                        let x = rd(a, base, t.size);
                        pc = cases.iter().find(|c| trunc(c.0, t.size) == x).map_or(*other, |c| c.1) as usize;
                    }
                    Op::Assert { a, expected, fail } => {
                        if (rd(a, base, 1) != 0) != *expected {
                            pc = *fail as usize;
                        }
                    }
                    Op::Call { e, args, d, next, unwind, .. } => {
                        enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                            fill!(args, nb, nc);
                        });
                    }
                    Op::CallPtr { f, args, d, next, unwind, sig, seen, .. } => {
                        let target = rd(f, base, 8) as usize;
                        let Some(e) = crate::ffi::entry_of(target) else {
                            self.call_native(target, sig, args, d, base).map_err(|m| self.trace(m, code, &frames))?;
                            pc = *next as usize;
                            continue;
                        };
                        if seen.get().is_none() {
                            seen.set(Some(e));
                        }
                        enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                            fill!(args, nb, nc);
                        });
                    }
                    Op::CallDyn(y) => {
                        let mut c = 0;
                        let vt = match (&y.args[0], y.by_value) {
                            (Val::P(p), true) => lp(p, base).1,
                            (v, _) => (src(v, base, &mut c) as *const usize).add(1).read_unaligned(),
                        };
                        let e = match y.seen.find(vt) {
                            Some(e) => e,
                            None => self.virtual_target(y, vt).map_err(|m| self.trace(m, code, &frames))?,
                        };
                        enter!(e, lp(&y.d, base).0, y.next, y.unwind, None, |nb, nc| {
                            fill!(y.args, nb, nc);
                        });
                    }
                    Op::DropAt { e, p, next, unwind } => {
                        let (a, m) = lp(p, base);
                        let e = match e {
                            Some(e) => *e,
                            None => {
                                let d = (*(m as *const VTable<'db>)).drop;
                                if d == 0 {
                                    pc = *next as usize;
                                    continue;
                                }
                                crate::ffi::entry_of(d).ok_or_else(|| Fault::Error("native destructor".into()))?
                            }
                        };
                        enter!(e, base, *next, *unwind, None, |nb, nc| {
                            // Code replaced by an error has no parameters.
                            if let Some(&(o, n)) = nc.args.first() {
                                let s = nb.add(o as usize) as *mut usize;
                                *s = a as usize;
                                if n == 16 {
                                    *s.add(1) = m;
                                }
                            }
                        });
                    }
                    Op::Native { f, args, d, .. } => {
                        if let Err(m) = native(f, args, d, base) {
                            return Err(match t.exiting.take() {
                                Some(c) => Fault::Exit(c),
                                None => self.trace(m, code, &frames),
                            });
                        }
                    }
                    Op::Catch { args, d, next } => {
                        let (f, data, catch) = (rd(&args[0], base, 8), rd(&args[1], base, 8), rd(&args[2], base, 8));
                        // 1 if the call panics: written ahead of time, corrected on normal return by `Return`.
                        (lp(d, base).0 as *mut u32).write_unaligned(1);
                        let Some(e) = crate::ffi::entry_of(f as usize) else {
                            return Err(Fault::Error("catch_unwind on a native function".into()));
                        };
                        enter!(
                            e,
                            lp(d, base).0,
                            *next,
                            NONE,
                            Some((data as usize as *const u8, catch as usize)),
                            |nb, nc| {
                                *(nb.add(nc.args[0].0 as usize) as *mut u64) = data as u64;
                            }
                        );
                    }
                    Op::Raise { a, unwind } => {
                        let p = rd(a, base, 16);
                        payload = [p as usize, (p >> 64) as usize];
                        if std::env::var_os("KAO_STACK").is_some() {
                            eprintln!("panic: {:?}", self.trace(String::new(), code, &frames));
                        }
                        raise!(*unwind);
                    }
                    Op::Return => leave!(),
                    Op::Resume => raise!(NONE),
                    Op::Unreachable => {
                        return Err(self.trace("unreachable instruction executed".into(), code, &frames));
                    }
                    Op::Failed => {
                        let m = crate::jit::error();
                        return Err(match t.exiting.take() {
                            Some(c) => Fault::Exit(c),
                            None => self.trace(m, code, &frames),
                        });
                    }
                    Op::Jit { f, entry } => {
                        let f: extern "C" fn(*mut u8, u32, *const Thread) -> u32 = std::mem::transmute(*f);
                        let r = f(base, *entry, t);
                        if r == crate::jit::DONE {
                            leave!();
                            continue;
                        }
                        pc = r as usize;
                        // Pending direct calls: their frames become those of the interpreter.
                        let mut recs = t.recs.borrow_mut();
                        while let Some(r) = recs.pop() {
                            let (next, unwind) = match &code.ops[pc] {
                                Op::Call { next, unwind, .. }
                                | Op::CallPtr { next, unwind, .. }
                                | Op::DropAt { next, unwind, .. } => (*next, *unwind),
                                Op::CallDyn(y) => (y.next, y.unwind),
                                _ => unreachable!("pending call"),
                            };
                            frames.push(Frame { code, base, sp, ret: out, next, unwind, catch: None });
                            (code, base, sp, out, pc) =
                                (&*(r.code as *const Code<'db>), r.base, r.sp, r.out, r.pc as usize);
                        }
                    }
                    Op::Tick(b) => {
                        if self.world.contended() {
                            self.pause();
                        }
                        if code.hits.tick() > self.jit_after
                            && let Some(n) = self.compile(code)
                            && let Some((_, to)) = n.heads.iter().find(|h| h.0 == *b)
                        {
                            code = n;
                            pc = *to as usize;
                        }
                    }
                    Op::Trap(m) => {
                        let Some((e, text)) = self.trap_panic(m) else {
                            return Err(self.trace(m.clone(), code, &frames));
                        };
                        enter!(e, base, NONE, NONE, None, |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut [usize; 2]) = text;
                            for (o, _) in nc.args.iter().skip(1) {
                                *(nb.add(*o as usize) as *mut usize) = 0;
                            }
                        });
                    }
                    op => pure(op, base),
                }
            }
        }
    }
    /// Calls a function pointer that does not come from the machine.
    #[cold]
    unsafe fn call_native(
        &self,
        target: usize,
        sig: &Res<crate::ffi::Sig>,
        args: &[Val],
        d: &Lp,
        base: *mut u8,
    ) -> Res<()> {
        let (mut c, mut p) = ([0u128; 16], [std::ptr::null_mut::<u8>(); 16]);
        let s = sig.as_ref().map_err(|m| format!("native pointer: {m}"))?;
        unsafe {
            for (i, v) in args.iter().enumerate() {
                p[i] = src(v, base, &mut c[i]) as *mut u8;
            }
            s.call(Handle::new(self), target, &p, lp(d, base).0)
        }
    }
    /// Finds, and remembers, the method behind a virtual table met for the first time at this call site.
    #[cold]
    unsafe fn virtual_target(&self, y: &Dyn<'db>, vt: usize) -> Res<&'db Entry<'db>> {
        let table = unsafe { &*(vt as *const VTable<'db>) };
        self.locked(|| {
            let ga = GenericArgs::new_from_iter(
                y.ga.iter().enumerate().map(|(i, a)| if i == 0 { table.ty.into() } else { a }),
            );
            let To::Inst(i) = resolve(&self.cx, y.f, ga)? else { return Err("native virtual target".into()) };
            let e = match table.old.get() {
                Some(o) => self.old_method(o, i),
                None => self.entry(i),
            };
            y.seen.push(vt, e);
            Ok(e)
        })
    }
    /// If the program can be reloaded, code that cannot run is a panic: `core::panicking::panic`, and its text.
    #[cold]
    fn trap_panic(&self, m: &str) -> Option<(&'db Entry<'db>, [usize; 2])> {
        if !self.live {
            return None;
        }
        note_trap(m);
        self.locked(|| {
            let f = crate::find::function(self.cx.db, base_db::LangCrateOrigin::Core, &["panicking", "panic"])?;
            let text = format!("code that cannot run: {m}");
            Some((self.entry(Inst::Fn(f, GenericArgs::empty())), [self.leak(text.as_bytes()) as usize, text.len()]))
        })
    }
    fn trace(&self, m: String, code: &Code<'db>, frames: &[Frame<'db>]) -> Fault {
        let at: Vec<&str> = std::iter::once(code.name.as_str())
            .chain(frames.iter().rev().map(|f| f.code.name.as_str()))
            .take(std::env::var("KAO_STACK").ok().and_then(|n| n.parse().ok()).unwrap_or(6))
            .collect();
        Fault::Error(format!("{m} [stack: {}]", at.join(" < ")))
    }
}

static TRAPS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(vec![]);
pub(crate) fn note_trap(m: &str) {
    let mut traps = TRAPS.lock().unwrap_or_else(|e| e.into_inner());
    if !traps.iter().any(|t| t == m) {
        traps.push(m.to_owned());
    }
}
/// Code that could not run, and made a reloadable program panic.
pub fn traps() -> Vec<String> {
    TRAPS.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// Instruction without jump or call.
#[inline(always)]
pub unsafe fn pure(op: &Op<'_>, base: *mut u8) {
    unsafe {
        match op {
            Op::Copy { d, s, n } => {
                let d = lp(d, base).0;
                match s {
                    Val::P(s) => std::ptr::copy(lp(s, base).0, d, *n),
                    Val::C(c) => std::ptr::copy(c as *const Bits as *const u8, d, (*n).min(16)),
                    Val::M(p) => std::ptr::copy(*p, d, *n),
                }
            }
            Op::Addr { d, p, fat } => {
                let (a, m) = lp(p, base);
                let d = lp(d, base).0 as *mut usize;
                d.write_unaligned(a as usize);
                if *fat {
                    d.add(1).write_unaligned(m);
                }
            }
            Op::Bin { op, t, u, d, a, b } => {
                let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                let (v, _) = arith(*op, *t, x, y, *u);
                wr(lp(d, base).0, v, if op.is_cmp() { 1 } else { t.size });
            }
            Op::Checked { op, t, u, d, f, a, b } => {
                let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                let (v, o) = arith(*op, *t, x, y, *u);
                wr(lp(d, base).0, v, t.size);
                *lp(f, base).0 = o as u8;
            }
            Op::BytesEq { d, a, b, len } => {
                let n = if len.is_some() { 8 } else { 16 };
                let (x, y) = (rd(a, base, n), rd(b, base, n));
                let (nx, ny) = len.map_or(((x >> 64) as usize, (y >> 64) as usize), |l| (l, l));
                let eq = nx == ny
                    && std::slice::from_raw_parts(x as u64 as *const u8, nx)
                        == std::slice::from_raw_parts(y as u64 as *const u8, ny);
                *lp(d, base).0 = eq as u8;
            }
            Op::Un { op, t, d, a } => {
                let x = rd(a, base, t.size.max(1));
                let v = match (op, t.kind, t.size) {
                    (_, _, 0) => x ^ 1,
                    (Un::Not, ..) => !x,
                    (Un::Neg, Kind::F, n) => x ^ (1u128 << (n as u32 * 8 - 1)),
                    (Un::Neg, ..) => x.wrapping_neg(),
                };
                wr(lp(d, base).0, v, t.size.max(1));
            }
            Op::Conv { from, to, d, a } => {
                let x = rd(a, base, from.size);
                wr(lp(d, base).0, convert(*from, *to, x), to.size);
            }
            Op::Fatten { d, s, meta } => {
                let p = rd(s, base, 8) as usize;
                let d = lp(d, base).0 as *mut usize;
                d.write_unaligned(p);
                d.add(1).write_unaligned(*meta);
            }
            Op::Repeat { d, s, n, count } => {
                let d = lp(d, base).0;
                let mut c = 0;
                let s = src(s, base, &mut c);
                if *n == 1 {
                    std::ptr::write_bytes(d, *s, *count);
                } else {
                    for i in 0..*count {
                        std::ptr::copy(s, d.add(i * n), *n);
                    }
                }
            }
            Op::SetTag { d, tag, variant } => set_tag(lp(d, base).0, tag, *variant),
            Op::Variant { d, p, tag, discr, size } => {
                let v = get_variant(lp(p, base).0, tag);
                wr(
                    lp(d, base).0,
                    match discr {
                        Some(t) => t[v as usize],
                        None => v as u128,
                    },
                    *size,
                );
            }
            Op::Load { d, p, n } => {
                crate::intrinsics::atomic_load(rd(p, base, 8) as usize as *const u8, lp(d, base).0, *n);
            }
            Op::Store { p, s, n } => {
                let mut c = 0;
                crate::intrinsics::atomic_store(rd(p, base, 8) as usize as *mut u8, src(s, base, &mut c), *n);
            }
            Op::Len { d, p, fixed } => {
                let n = match fixed {
                    Some(n) => *n,
                    None => lp(p, base).1,
                };
                (lp(d, base).0 as *mut usize).write_unaligned(n);
            }
            _ => unreachable!("control instruction"),
        }
    }
}
/// Calls a native function with arguments of the frame.
#[inline(always)]
pub unsafe fn native(f: &crate::intrinsics::NativeFn, args: &[Val], d: &Lp, base: *mut u8) -> Res<()> {
    unsafe {
        let mut c = [0u128; 16];
        let mut p = [std::ptr::null_mut::<u8>(); 16];
        for (i, v) in args.iter().enumerate() {
            p[i] = src(v, base, &mut c[i]) as *mut u8;
        }
        f(&p, lp(d, base).0)
    }
}

/// Address and metadata of a place.
#[inline(always)]
unsafe fn lp(p: &Lp, base: *mut u8) -> (*mut u8, usize) {
    unsafe {
        let (mut a, mut m) = (base.add(p.base as usize), 0usize);
        for s in p.steps.iter() {
            match *s {
                Step::Off(o) => a = a.wrapping_add(o),
                Step::Deref => a = (a as *const *mut u8).read_unaligned(),
                Step::DerefFat => {
                    m = (a as *const usize).add(1).read_unaligned();
                    a = (a as *const *mut u8).read_unaligned();
                }
                Step::Index { local, stride } => {
                    a = a
                        .wrapping_add((base.add(local as usize) as *const usize).read_unaligned().wrapping_mul(stride));
                }
                Step::FromEnd { offset, stride } => a = a.wrapping_add((m - offset) * stride),
                Step::Sub { from, cut, stride } => {
                    a = a.wrapping_add(from * stride);
                    m -= cut;
                }
                Step::DynOff(o) => a = a.wrapping_add(o.next_multiple_of((*(m as *const VTable<'_>)).align)),
            }
        }
        (a, m)
    }
}
#[inline(always)]
unsafe fn src(v: &Val, base: *mut u8, c: &mut u128) -> *const u8 {
    match v {
        Val::P(p) => unsafe { lp(p, base).0 },
        Val::C(x) => {
            *c = x.get();
            c as *const u128 as *const u8
        }
        Val::M(p) => *p,
    }
}
#[inline(always)]
unsafe fn rd(v: &Val, base: *mut u8, n: u8) -> u128 {
    match v {
        Val::C(c) => c.get(),
        Val::P(p) => unsafe { load(lp(p, base).0, n) },
        Val::M(p) => unsafe { load(*p, n) },
    }
}
#[inline(always)]
pub unsafe fn load(p: *const u8, n: u8) -> u128 {
    unsafe {
        match n {
            0 => 0,
            1 => *p as u128,
            2 => (p as *const u16).read_unaligned() as u128,
            4 => (p as *const u32).read_unaligned() as u128,
            8 => (p as *const u64).read_unaligned() as u128,
            16 => (p as *const u128).read_unaligned(),
            _ => {
                let mut b = 0u128;
                std::ptr::copy(p, &mut b as *mut u128 as *mut u8, n as usize);
                b
            }
        }
    }
}
#[inline(always)]
pub unsafe fn wr(p: *mut u8, v: u128, n: u8) {
    unsafe {
        match n {
            0 => {}
            1 => *p = v as u8,
            2 => (p as *mut u16).write_unaligned(v as u16),
            4 => (p as *mut u32).write_unaligned(v as u32),
            8 => (p as *mut u64).write_unaligned(v as u64),
            _ => std::ptr::copy(&v as *const u128 as *const u8, p, n as usize),
        }
    }
}
pub fn sext(v: u128, n: u8) -> i128 {
    if n == 0 || n >= 16 {
        v as i128
    } else {
        let s = 128 - n as u32 * 8;
        ((v << s) as i128) >> s
    }
}

/// Result (not truncated) and overflow.
pub fn arith(op: Bin, t: Num, a: u128, b: u128, u: Num) -> (u128, bool) {
    use Bin::*;
    macro_rules! float {
        ($f:ty, $b:ty) => {{
            let (x, y) = (<$f>::from_bits(a as $b), <$f>::from_bits(b as $b));
            let r = match op {
                Add => x + y,
                Sub => x - y,
                Mul => x * y,
                Div => x / y,
                Rem => x % y,
                Eq => return ((x == y) as u128, false),
                Ne => return ((x != y) as u128, false),
                Lt => return ((x < y) as u128, false),
                Le => return ((x <= y) as u128, false),
                Gt => return ((x > y) as u128, false),
                Ge => return ((x >= y) as u128, false),
                _ => unreachable!(),
            };
            (r.to_bits() as u128, false)
        }};
    }
    macro_rules! int {
        ($x:expr, $y:expr, $fits:expr) => {{
            let (x, y) = ($x, $y);
            let o = |(r, o): (_, bool)| (r as u128, o || !$fits(r));
            match op {
                Add => o(x.overflowing_add(y)),
                Sub => o(x.overflowing_sub(y)),
                Mul => o(x.overflowing_mul(y)),
                Div => {
                    if y == 0 {
                        (0, true)
                    } else {
                        o(x.overflowing_div(y))
                    }
                }
                Rem => {
                    if y == 0 {
                        (0, true)
                    } else {
                        o(x.overflowing_rem(y))
                    }
                }
                And => ((x & y) as u128, false),
                Or => ((x | y) as u128, false),
                Xor => ((x ^ y) as u128, false),
                Eq => ((x == y) as u128, false),
                Ne => ((x != y) as u128, false),
                Lt => ((x < y) as u128, false),
                Le => ((x <= y) as u128, false),
                Gt => ((x > y) as u128, false),
                Ge => ((x >= y) as u128, false),
                Shl | Shr => {
                    let bits = t.size as u128 * 8;
                    let n = (b & (bits - 1)) as u32;
                    (if op == Shl { (x << n) as u128 } else { (x >> n) as u128 }, trunc(b, u.size) >= bits)
                }
            }
        }};
    }
    match (t.kind, t.size) {
        (Kind::F, 4) => float!(f32, u32),
        (Kind::F, _) => float!(f64, u64),
        (Kind::I, n) => {
            int!(sext(a, n), sext(b, if matches!(op, Shl | Shr) { u.size } else { n }), |r: i128| sext(r as u128, n)
                == r)
        }
        // The address of a wide pointer weighs more than its metadata.
        (Kind::Fat, _) => int!(a.rotate_left(64), b.rotate_left(64), |_: u128| true),
        (Kind::U, n) => int!(a, b, |r: u128| trunc(r, n) == r),
    }
}

pub fn convert(f: Num, t: Num, x: u128) -> u128 {
    macro_rules! to_int {
        ($v:expr) => {{
            let v = $v;
            if t.kind == Kind::I {
                let (lo, hi) = (
                    sext(1u128 << (t.size as u32 * 8 - 1), t.size),
                    sext((1u128 << (t.size as u32 * 8 - 1)) - 1, t.size),
                );
                (v as i128).clamp(lo, hi) as u128
            } else {
                (v as u128).min(trunc(u128::MAX, t.size))
            }
        }};
    }
    match (f.kind, t.kind) {
        (Kind::F, Kind::F) => match (f.size, t.size) {
            (4, 8) => (f32::from_bits(x as u32) as f64).to_bits() as u128,
            (8, 4) => (f64::from_bits(x as u64) as f32).to_bits() as u128,
            _ => x,
        },
        (Kind::F, _) => {
            if f.size == 4 {
                to_int!(f32::from_bits(x as u32))
            } else {
                to_int!(f64::from_bits(x as u64))
            }
        }
        (k, Kind::F) => match (k == Kind::I, t.size) {
            (true, 4) => (sext(x, f.size) as f32).to_bits() as u128,
            (true, _) => (sext(x, f.size) as f64).to_bits() as u128,
            (false, 4) => (x as f32).to_bits() as u128,
            (false, _) => (x as f64).to_bits() as u128,
        },
        (Kind::I, _) => sext(x, f.size) as u128,
        _ => x,
    }
}

pub unsafe fn get_variant(p: *const u8, t: &Tag) -> u32 {
    match &t.enc {
        Enc::Single(v) => *v,
        Enc::Direct(d) => {
            let x = unsafe { load(p.add(t.off), t.size) };
            d.iter().position(|d| *d == x).unwrap_or(0) as u32
        }
        Enc::Niche { untagged, first, last, start } => {
            let r = trunc(unsafe { load(p.add(t.off), t.size) }.wrapping_sub(*start), t.size);
            if r <= (*last - *first) as u128 { *first + r as u32 } else { *untagged }
        }
    }
}
pub unsafe fn set_tag(p: *mut u8, t: &Tag, v: u32) {
    match &t.enc {
        Enc::Single(_) => {}
        Enc::Direct(d) => unsafe { wr(p.add(t.off), d[v as usize], t.size) },
        Enc::Niche { untagged, first, start, .. } => {
            if v != *untagged {
                unsafe { wr(p.add(t.off), start.wrapping_add((v - first) as u128), t.size) }
            }
        }
    }
}
/// Text of an uncaught panic, if its payload is a string.
fn payload_text(m: &Machine<'_>, p: [usize; 2]) -> String {
    use hir_ty::next_solver::TyKind;
    use rustc_type_ir::inherent::IntoKind;
    let ty = unsafe { (*(p[1] as *const VTable<'_>)).ty };
    match ty.kind() {
        TyKind::Ref(_, t, _) if matches!(t.kind(), TyKind::Str) => unsafe { (*(p[0] as *const &str)).to_owned() },
        // Same version of the library in the machine and in the program, hence the same layout: `text_payload` also relies on it.
        TyKind::Adt(a, _) if m.locked(|| crate::find::string(m.cx.db)) == Some(a.def_id()) => unsafe {
            (*(p[0] as *const String)).clone()
        },
        _ => format!("payload of type {}", m.locked(|| format!("{ty:?}"))),
    }
}

/// Machine as seen from native functions, which cannot carry its lifetime.
///
/// Several threads use the same `Machine` through copies of it, although `Machine` is not `Sync`. What makes that right:
/// - the `Table`s, `cx` and rust-analyzer's database are only touched under the translation lock (`Machine::locked`), or when
///   every thread is stopped (`Machine::alone`): debug builds check it at each access to a `Table`;
/// - what the running code reads without the lock is a `Shared`, an atomic or a `Mutex`;
/// - the `Cell`s are only written under the lock too, and those that the running code reads without it (`epoch`, `VTable::old`)
///   when every thread is stopped; `ops` belongs to `count`, which runs alone;
/// - `Thread` belongs to its thread, `active` excepted, which is atomic.
#[derive(Clone, Copy)]
pub struct Handle(*const ());
// See above.
unsafe impl Send for Handle {}
impl Handle {
    pub fn new(m: &Machine<'_>) -> Self {
        Handle(m as *const Machine<'_> as *const ())
    }
    /// The machine lives in a box and is never dropped before its code.
    pub fn raw(&self) -> usize {
        self.0 as usize
    }
    /// # Safety
    /// `p` must come from `raw`.
    pub unsafe fn from_raw(p: usize) -> Self {
        Handle(p as *const ())
    }
    pub fn get(&self) -> &Machine<'static> {
        unsafe { &*(self.0 as *const Machine<'static>) }
    }
}
