//! The machine: tables of what is translated, and entry points to run a program.
use std::{cell::Cell, collections::HashMap, rc::Rc};

use base_db::Crate;
use hir_def::{DefWithBodyId, FunctionId, HasModule, StaticId, hir::ExprId, signatures::FunctionSignature};
use hir_ty::{
    InferBodyId,
    db::HirDatabase,
    next_solver::{GenericArgs, Ty},
};

use crate::{
    Res,
    codegen::{bytecode::*, generate::generate},
    il::{
        lower::{self, Root},
        shims,
        ty::Cx,
        *,
    },
    reload::{Changes, depend::Deps, prepare::Preparation},
    runtime::{
        bridge::Bridge,
        constants::Constants,
        diagnostics::Diagnostics,
        foreign::Foreign,
        locations::Locations,
        memory::Upkeep,
        sync::{Program, Table},
        tiers::Tiers,
    },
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

/// What was translated, and the state of each component, which keeps its own to itself.
pub struct Machine<'db> {
    pub cx: Cx<'db>,
    pub entries: Table<HashMap<Inst<'db>, &'db Entry<'db>>>,
    pub bodies: Table<HashMap<Key<'db>, Rc<Res<Body<'db>>>>>,
    pub vtables: Table<HashMap<Ty<'db>, *const VTable<'db>>>,
    pub(crate) bytes: Table<HashMap<Box<[u8]>, *const u8>>,
    /// `TypeId` of each type, without its lifetimes: an address that nothing else has. Kept across reloads, because the
    /// program holds some of them.
    pub type_ids: Table<HashMap<Ty<'db>, usize>>,
    /// The program can be reloaded: its code is not inlined in the callers, and a translation
    /// error becomes a panic instead of stopping the machine.
    pub live: bool,
    pub constants: Constants<'db>,
    pub locations: Locations<'db>,
    pub foreign: Foreign,
    /// Threads, general stop and translation lock, which protects the tables above.
    pub program: Program,
    pub tiers: Tiers<'db>,
    pub changes: Changes<'db>,
    pub preparation: Preparation<'db>,
    pub upkeep: Upkeep,
    pub diagnostics: Diagnostics,
    /// Dependencies run natively.
    pub bridge: Option<Box<Bridge<'db>>>,
    pub(crate) deps: Table<Deps<'db>>,
    /// What runs before `main`, for this version and this crate (see `startup`).
    pub(crate) startup: Table<Option<((u32, Crate), Vec<StaticId>)>>,
}
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
pub enum Key<'db> {
    Item(InferBodyId<'db>),
    Closure(hir_ty::db::InternedClosureId<'db>),
    Inline(InferBodyId<'db>, ExprId, bool),
}

pub(crate) fn layout(n: usize, a: usize) -> std::alloc::Layout {
    std::alloc::Layout::from_size_align(n.max(1), a.max(1)).unwrap()
}

impl<'db> Machine<'db> {
    pub fn new(db: &'db dyn HirDatabase, krate: Crate) -> Box<Self> {
        Box::new(Machine {
            cx: Cx::new(db, Cx::env_empty(krate), false),
            entries: Default::default(),
            bodies: Default::default(),
            vtables: Default::default(),
            bytes: Default::default(),
            type_ids: Default::default(),
            live: false,
            constants: Default::default(),
            locations: Default::default(),
            foreign: Default::default(),
            program: Default::default(),
            tiers: Default::default(),
            changes: Default::default(),
            preparation: Default::default(),
            upkeep: Default::default(),
            diagnostics: Default::default(),
            bridge: None,
            deps: Default::default(),
            startup: Default::default(),
        })
    }
    /// Optimizes from the second call or loop turn on: used to test the optimizer.
    pub fn eager(mut self: Box<Self>) -> Box<Self> {
        self.tiers.eager();
        self
    }
    /// Allows reloading and successive runs.
    pub fn live(mut self: Box<Self>) -> Box<Self> {
        self.live = true;
        self
    }
    /// Gives access to the C libraries that this project compiles or asks for (see `libs`).
    pub fn with_libs(mut self: Box<Self>, project: &std::path::Path) -> Box<Self> {
        self.foreign.set_libs(Some(project));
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
            self.bridge = Some(hir_ty::attach_db(self.cx.db, || Bridge::open(&self, project, bin, natives))?);
        }
        Ok(self)
    }
    /// Runs a function without parameters and returns the bytes of its result. Also waits for the detached
    /// threads it leaves: the caller can then use the database, which cannot be shared.
    pub fn run(&self, f: FunctionId) -> Result<Vec<u8>, Fault> {
        let r = self.inside(|| self.run_alone(f));
        while self.program.has_threads() {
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
        self.program.guard_fork();
        self.inside(|| {
            let (start, main) = self.locked(|| {
                let start =
                    crate::front::find::function(self.cx.db, base_db::LangCrateOrigin::Std, &["rt", "lang_start"])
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
                    crate::codegen::abi::Sig::new(&self.cx, &[], ret, true)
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
            self.program.start_main();
            self.thread().stacks.of_main();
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
        if self.program.has_threads() {
            return false;
        }
        self.locked(|| self.constants.rewind());
        self.program.delete_keys();
        true
    }
    /// Number of instructions executed by `f`.
    pub fn count(&self, f: FunctionId) -> Result<u64, Fault> {
        let (r, n) = self.diagnostics.during(|| self.run(f));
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
        self.cx.rec.push(|| crate::reload::depend::Raw::Inst(i));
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
        let (name, lacking) = (self.name(&e.inst), self.preparation.lacking());
        let ctx = |m: String| format!("{m} [in {name}]");
        let c = match shims::body(&self.cx, &e.inst).map_err(ctx)? {
            Some(b) => generate(self, e.inst, &b, GenericArgs::empty(), name.clone()),
            None => {
                if let Inst::Poll(c, m, a) = e.inst {
                    let c = self.cx.coroutine(c, m).map_err(ctx)?;
                    generate(self, e.inst, &c.poll, a, name.clone())
                } else if let Inst::Drop(t) = e.inst
                    && let Some((c, m, a)) = coroutine::of(t)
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
        if self.preparation.lacking() != lacking {
            return Err(format!("{name}: C libraries not loaded yet"));
        }
        let mut c = c;
        c.shrink();
        let c: &'db Code<'db> = Box::leak(Box::new(c));
        c.entry.set(Some(e));
        e.code.set(Some(c));
        Ok(c)
    }
    /// First call: in a reloadable program, a function that cannot be translated panics.
    #[cold]
    pub(crate) fn first(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        self.relieve(self.thread());
        self.locked(|| self.first_alone(e))
    }
    fn first_alone(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        match self.code(e) {
            Err(m) if self.live && !self.preparation.is_active() => {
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
    pub fn vtable(&self, t: Ty<'db>) -> Res<*const VTable<'db>> {
        self.cx.rec.push(|| crate::reload::depend::Raw::Ty(t));
        if let Some(v) = self.vtables.borrow().get(&t) {
            return Ok(*v);
        }
        let l = self.cx.layout(t)?;
        let drop = if self.cx.needs_drop(t) {
            let p = self.cx.mk_ptr(t);
            self.pointer(self.entry(Inst::Drop(t)), || {
                crate::codegen::abi::Sig::new(&self.cx, &[p], self.cx.unit(), true)
            })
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
    /// Keeps the first error of a callback, returned when the native code returns.
    pub fn fail(&self, f: Fault) {
        let failed = &self.thread().failed;
        let old = failed.take();
        failed.set(Some(old.unwrap_or(f)));
    }
    pub fn type_id(&self, t: Ty<'db>) -> usize {
        let t = self.cx.identity(t);
        self.cx.rec.push(|| crate::reload::depend::Raw::Ty(t));
        *self.type_ids.borrow_mut().entry(t).or_insert_with(|| Box::leak(Box::new(0u64)) as *const u64 as usize)
    }
    pub fn leak(&self, b: &[u8]) -> *const u8 {
        *self
            .bytes
            .borrow_mut()
            .entry(b.into())
            .or_insert_with(|| Box::leak::<'static>(b.to_vec().into_boxed_slice()).as_ptr())
    }
}

/// Machine as seen from native functions, which cannot carry its lifetime.
///
/// Several threads use the same `Machine` through copies of it, although `Machine` is not `Sync`. What makes that right:
/// - the `Table`s, `cx` and rust-analyzer's database are only touched under the translation lock (`Machine::locked`), or when
///   every thread is stopped (`Machine::alone`): debug builds check it at each access to a `Table`;
/// - what the running code reads without the lock is a `Shared`, an atomic or a `Mutex`;
/// - the `Cell`s are only written under the lock too, and those that the running code reads without it (`epoch`, `VTable::old`)
///   when every thread is stopped; the count of the instructions belongs to `Machine::count`, which runs alone;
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
