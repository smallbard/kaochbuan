//! Instantiation: the generic IL becomes resolved code (offsets, sizes, call targets).
use std::cell::{Cell, RefCell};

use either::Either;
use hir_def::{
    CallableDefId, DefWithBodyId, FunctionId, HasModule, ItemContainerId, Lookup, VariantId,
    signatures::{FunctionSignature, StaticFlags, StaticSignature},
};
use hir_ty::{
    layout::{Layout, RustcEnumVariantIdx, TagEncoding, Variants},
    method_resolution::{is_dyn_method, lookup_impl_const},
    next_solver::{ConstKind, GenericArgs, Ty, TyKind},
};
use rustc_type_ir::{
    ClosureKind,
    inherent::{GenericArgs as _, IntoKind},
};

use base_db::LangCrateOrigin;

use crate::{
    Res, bail,
    coroutine::{STATE, UPVARS},
    fast::{self, K},
    il::*,
    interp::Machine,
    intrinsics::{self, NativeFn},
    opt::Ir,
    sync::{Count, Shared},
    ty::Cx,
};

pub use crate::steps::Steps;

pub const NONE: u32 = u32::MAX;

/// Memory access: base in the frame, then steps.
#[derive(Clone, PartialEq)]
pub struct Lp {
    pub base: u32,
    pub steps: Steps,
}
/// Constant of 16 bytes. Aligned on 8 bytes, unlike `u128`, so as not to make every instruction bigger.
#[derive(Clone, Copy, PartialEq, Hash)]
#[repr(transparent)]
pub struct Bits([u64; 2]);
impl Bits {
    #[inline(always)]
    pub fn get(&self) -> u128 {
        self.0[0] as u128 | (self.0[1] as u128) << 64
    }
}
impl Val {
    #[inline(always)]
    pub fn c(v: u128) -> Val {
        Val::C(Bits([v as u64, (v >> 64) as u64]))
    }
}
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Step {
    Off(usize),
    Deref,
    DerefFat,
    Index {
        local: u32,
        stride: usize,
    },
    FromEnd {
        offset: usize,
        stride: usize,
    },
    Sub {
        from: usize,
        cut: usize,
        stride: usize,
    },
    /// Final `dyn` field: aligned according to the vtable.
    DynOff(usize),
}
#[derive(Clone)]
pub enum Val {
    P(Lp),
    C(Bits),
    M(*const u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    U,
    I,
    F,
    Fat,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Num {
    pub kind: Kind,
    pub size: u8,
}

/// Reading and writing the discriminant.
#[derive(Debug, Clone)]
pub struct Tag {
    pub off: usize,
    pub size: u8,
    pub enc: Enc,
}
#[derive(Debug, Clone)]
pub enum Enc {
    /// Discriminant value of each variant.
    Direct(Box<[u128]>),
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        start: u128,
    },
    Single(u32),
}

#[derive(Clone)]
pub enum Op<'db> {
    Copy {
        d: Lp,
        s: Val,
        n: usize,
    },
    Addr {
        d: Lp,
        p: Lp,
        fat: bool,
    },
    Bin {
        op: Bin,
        t: Num,
        u: Num,
        d: Lp,
        a: Val,
        b: Val,
    },
    Checked {
        op: Bin,
        t: Num,
        u: Num,
        /// Receives the overflow.
        f: Lp,
        d: Lp,
        a: Val,
        b: Val,
    },
    BytesEq {
        d: Lp,
        a: Val,
        b: Val,
        len: Option<usize>,
    },
    Un {
        op: Un,
        t: Num,
        d: Lp,
        a: Val,
    },
    Conv {
        from: Num,
        to: Num,
        d: Lp,
        a: Val,
    },
    /// Completes a thin pointer with its metadata.
    Fatten {
        d: Lp,
        s: Val,
        meta: usize,
    },
    Repeat {
        d: Lp,
        s: Val,
        n: usize,
        count: usize,
    },
    SetTag {
        d: Lp,
        tag: Box<Tag>,
        variant: u32,
    },
    Variant {
        d: Lp,
        p: Lp,
        tag: Box<Tag>,
        discr: Option<Box<[u128]>>,
        size: u8,
    },
    Len {
        d: Lp,
        p: Lp,
        fixed: Option<usize>,
    },
    Jump(u32),
    /// Jump back to a loop head: counted, to spot hot loops.
    Loop(u32),
    /// Loop head of the optimized code (block number): counts the turns and lets the other threads through.
    Tick(u32),
    /// Machine code, by one of its entries; it returns the number of the instruction to run next.
    Jit {
        f: usize,
        entry: u32,
    },
    /// Atomic read and write of `n` bytes at address `p`, in the strictest
    /// order: rust-analyzer does not tell which one the program asks for.
    Load {
        d: Lp,
        p: Val,
        n: u8,
    },
    Store {
        p: Val,
        s: Val,
        n: u8,
    },
    /// A native function called by the machine code failed.
    Failed,
    /// Safepoint of the machine code: lets a reload happen.
    Yield,
    /// Operations specialized by the optimizer.
    Fast {
        f: fast::F,
        k: K,
    },
    FastBr {
        f: fast::C,
        k: K,
        yes: u32,
        no: u32,
    },
    /// Computation that panics if it overflows.
    FastOv {
        f: fast::C,
        k: K,
        fail: u32,
    },
    FastAssert {
        f: fast::C,
        k: K,
        expected: bool,
        fail: u32,
    },
    Switch {
        a: Val,
        t: Num,
        cases: Box<[(u128, u32)]>,
        other: u32,
    },
    /// Continues, or jumps to the block that panics.
    Assert {
        a: Val,
        expected: bool,
        fail: u32,
    },
    Call {
        e: &'db Entry<'db>,
        args: Box<[Val]>,
        sizes: Box<[u32]>,
        d: Lp,
        ret: usize,
        next: u32,
        unwind: u32,
    },
    CallPtr {
        f: Box<Val>,
        args: Box<[Val]>,
        sizes: Box<[u32]>,
        d: Lp,
        ret: usize,
        next: u32,
        unwind: u32,
        /// For a native target.
        sig: std::rc::Rc<Res<crate::ffi::Sig>>,
        /// Last target of the machine, whose shape the machine code follows.
        seen: std::rc::Rc<Shared<Option<&'db Entry<'db>>>>,
    },
    CallDyn(Box<Dyn<'db>>),
    DropAt {
        e: Option<&'db Entry<'db>>,
        p: Lp,
        next: u32,
        unwind: u32,
    },
    Native {
        f: NativeFn,
        args: Box<[Val]>,
        sizes: Box<[u32]>,
        d: Lp,
        ret: usize,
        /// For the machine code, which then avoids `f`.
        direct: Option<intrinsics::Direct>,
    },
    Catch {
        args: Box<[Val]>,
        d: Lp,
        next: u32,
    },
    Raise {
        a: Val,
        unwind: u32,
    },
    Return,
    Resume,
    Unreachable,
    /// Untranslated code: the error only appears if it is reached.
    Trap(String),
}
/// Why an operation goes to another one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Jump {
    Normal,
    /// To the code that panics.
    Fail,
    /// After a panic; `NONE`: in the caller.
    Unwind,
}
/// What the optimizer is allowed to do with an operation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Nature {
    /// Only computes what it writes: useless if nobody reads it.
    Pure,
    Effect,
    /// Last operation of a block.
    End,
}
/// Exhaustive on purpose: a new operation does not compile until it is described here.
impl Op<'_> {
    pub fn jumps(&mut self, f: &mut dyn FnMut(&mut u32, Jump)) {
        use Jump::*;
        match self {
            Op::Jump(t) | Op::Loop(t) => f(t, Normal),
            Op::Switch { cases, other, a: _, t: _ } => {
                cases.iter_mut().for_each(|c| f(&mut c.1, Normal));
                f(other, Normal);
            }
            Op::FastBr { yes, no, f: _, k: _ } => {
                f(yes, Normal);
                f(no, Normal);
            }
            Op::Assert { fail, .. } | Op::FastOv { fail, .. } | Op::FastAssert { fail, .. } => f(fail, Fail),
            Op::Raise { unwind, a: _ } => f(unwind, Unwind),
            Op::Call { next, unwind, .. } | Op::CallPtr { next, unwind, .. } | Op::DropAt { next, unwind, .. } => {
                f(next, Normal);
                f(unwind, Unwind);
            }
            Op::CallDyn(y) => {
                f(&mut y.next, Normal);
                f(&mut y.unwind, Unwind);
            }
            Op::Catch { next, args: _, d: _ } => f(next, Normal),
            // The number of `Tick` is that of its own block.
            Op::Tick(_)
            | Op::Copy { .. }
            | Op::Addr { .. }
            | Op::Bin { .. }
            | Op::Checked { .. }
            | Op::BytesEq { .. }
            | Op::Un { .. }
            | Op::Conv { .. }
            | Op::Fatten { .. }
            | Op::Repeat { .. }
            | Op::SetTag { .. }
            | Op::Variant { .. }
            | Op::Len { .. }
            | Op::Jit { .. }
            | Op::Load { .. }
            | Op::Store { .. }
            | Op::Failed
            | Op::Yield
            | Op::Fast { .. }
            | Op::Native { .. }
            | Op::Return
            | Op::Resume
            | Op::Unreachable
            | Op::Trap(_) => {}
        }
    }
    pub fn nature(&self) -> Nature {
        match self {
            Op::Copy { .. }
            | Op::Addr { .. }
            | Op::Bin { .. }
            | Op::Checked { .. }
            | Op::BytesEq { .. }
            | Op::Un { .. }
            | Op::Conv { .. }
            | Op::Repeat { .. }
            | Op::Variant { .. }
            | Op::Len { .. } => Nature::Pure,
            Op::Jump(_)
            | Op::Loop(_)
            | Op::Switch { .. }
            | Op::Call { .. }
            | Op::CallPtr { .. }
            | Op::CallDyn(_)
            | Op::DropAt { .. }
            | Op::Catch { .. }
            | Op::Raise { .. }
            | Op::Return
            | Op::Resume
            | Op::Unreachable
            | Op::Trap(_)
            | Op::FastBr { .. }
            | Op::Jit { .. }
            | Op::Failed => Nature::End,
            Op::Fatten { .. }
            | Op::SetTag { .. }
            | Op::Tick(_)
            | Op::Load { .. }
            | Op::Store { .. }
            | Op::Yield
            | Op::Fast { .. }
            | Op::FastOv { .. }
            | Op::FastAssert { .. }
            | Op::Assert { .. }
            | Op::Native { .. } => Nature::Effect,
        }
    }
    /// May write a part of its result before it has read everything: the result must not overlap what it reads.
    pub fn writes_early(&self) -> bool {
        matches!(self, Op::Native { .. } | Op::Repeat { .. })
    }
}
#[derive(Clone)]
pub struct Dyn<'db> {
    pub f: FunctionId,
    pub ga: GenericArgs<'db>,
    pub args: Box<[Val]>,
    pub sizes: Box<[u32]>,
    pub ret: usize,
    pub by_value: bool,
    pub d: Lp,
    pub next: u32,
    pub unwind: u32,
    /// Targets already seen at this call site, by vtable.
    pub seen: std::rc::Rc<Seen<'db>>,
}

/// List of virtual targets that only grows: read without a lock, extended under the translation lock.
#[derive(Default)]
pub struct Seen<'db>(Shared<Option<&'db Target<'db>>>);
pub struct Target<'db> {
    vtable: usize,
    entry: &'db Entry<'db>,
    next: Seen<'db>,
}
impl<'db> Seen<'db> {
    pub fn iter(&self) -> impl Iterator<Item = (usize, &'db Entry<'db>)> {
        std::iter::successors(self.0.get(), |t| t.next.0.get()).map(|t| (t.vtable, t.entry))
    }
    #[inline(always)]
    pub fn find(&self, vtable: usize) -> Option<&'db Entry<'db>> {
        self.iter().find(|t| t.0 == vtable).map(|t| t.1)
    }
    pub fn push(&self, vtable: usize, entry: &'db Entry<'db>) {
        let mut at = &self.0;
        while let Some(t) = at.get() {
            if t.vtable == vtable {
                return;
            }
            at = &t.next.0;
        }
        at.set(Some(Box::leak(Box::new(Target { vtable, entry, next: Default::default() }))));
    }
    /// Only when all threads are stopped.
    pub fn clear(&self) {
        self.0.set(None);
    }
}

/// There are hundreds of thousands of instructions, kept as long as the process.
const _: () = assert!(size_of::<Op<'_>>() <= 96);

#[derive(Default)]
pub struct Code<'db> {
    /// The frame must outlive the call.
    pub keep: bool,
    pub ops: Vec<Op<'db>>,
    pub frame: usize,
    pub align: usize,
    pub args: Vec<(u32, usize)>,
    pub ret: usize,
    pub name: String,
    /// Start of each block and registers (position, size), for the optimizer.
    pub starts: Vec<u32>,
    pub locals: Vec<(u32, u32)>,
    /// Calls and loop turns since the translation.
    pub hits: Count,
    /// Replaced by a reload: the active frames finish on it, without optimizing it.
    pub stale: Shared<bool>,
    pub entry: Shared<Option<&'db Entry<'db>>>,
    /// Optimized form before instruction selection, to inline it elsewhere. Absent: base code.
    pub opt: Option<Box<Ir<'db>>>,
    /// Where to resume a loop of the base code.
    pub osr: Vec<(u32, u32)>,
    /// Where to resume a loop of the optimized code, in the machine code.
    pub heads: Vec<(u32, u32)>,
    /// Machine code that other compiled functions can call directly, or 0.
    pub addr: Shared<usize>,
    pub jit: RefCell<Jit<'db>>,
    /// Nothing more to expect from the compilation: the result is in `machine`, or there will never be one.
    pub settled: Shared<bool>,
    pub machine: Shared<Option<&'db Code<'db>>>,
    /// Inlined functions: this code is outdated if one of them changes.
    pub inlined: Vec<&'db Entry<'db>>,
}

/// Progress of the compilation to machine code.
#[derive(Default)]
pub enum Jit<'db> {
    #[default]
    No,
    Pending(Box<crate::jit::Pending<'db>>),
}

impl Code<'_> {
    /// Gives back the spare room of the lists: a code is never freed, and no longer grows.
    pub fn shrink(&mut self) {
        self.ops.shrink_to_fit();
        self.args.shrink_to_fit();
        self.starts.shrink_to_fit();
        self.locals.shrink_to_fit();
        self.osr.shrink_to_fit();
        self.inlined.shrink_to_fit();
    }
    /// Summary of the place of the arguments and the result in the frame.
    pub fn shape(&self) -> u64 {
        shape(&self.args, self.ret)
    }
    /// Code of a function that cannot be translated: the error, if it is called.
    pub fn trap(name: String, m: String) -> Self {
        Code {
            ops: vec![Op::Trap(m), Op::Unreachable],
            frame: 16,
            align: 16,
            name,
            starts: vec![0, 1],
            stale: Shared::new(true),
            ..Default::default()
        }
    }
    /// Forgets the methods found through virtual tables.
    pub fn forget_targets(&self) {
        for op in &self.ops {
            if let Op::CallDyn(d) = op {
                d.seen.clear();
            }
        }
    }
}

pub fn shape(args: &[(u32, usize)], ret: usize) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::hash::DefaultHasher::new();
    (args, ret).hash(&mut h);
    h.finish()
}

/// Slot of the function table: the caller keeps the address, the code behind it can change.
pub struct Entry<'db> {
    pub inst: Inst<'db>,
    pub code: Shared<Option<&'db Code<'db>>>,
    /// Place of the arguments and the result, assumed fixed by the machine code of its callers.
    pub shape: Cell<Option<u64>>,
    /// The same, read by the machine code; 0 if unknown.
    pub digest: Cell<u64>,
    /// Type of the result, if it contains a future: the callers then depend on the body of that future.
    pub gives: Cell<Option<Ty<'db>>>,
}
impl<'db> Entry<'db> {
    pub fn new(inst: Inst<'db>) -> Self {
        Entry { inst, code: Default::default(), shape: Cell::new(None), digest: Cell::new(0), gives: Cell::new(None) }
    }
    /// Records the shape of `c`.
    pub fn fix(&self, c: &Code<'_>) {
        self.shape.set(Some(c.shape()));
        self.digest.set(c.shape());
    }
}

pub enum To<'db> {
    Inst(Inst<'db>),
    Dyn,
    Native(FunctionId, GenericArgs<'db>),
    Panic(&'static str),
}

pub fn tag_of<'db>(cx: &Cx<'db>, t: Ty<'db>, l: &Layout) -> Res<Tag> {
    let ptr = cx.db.target_data_layout_or_default(cx.env.krate);
    Ok(match &l.variants {
        Variants::Empty => Tag { off: 0, size: 0, enc: Enc::Single(0) },
        Variants::Single { index } => Tag { off: 0, size: 0, enc: Enc::Single(index.0 as u32) },
        Variants::Multiple { tag, tag_encoding, .. } => {
            let size = tag.size(ptr).bytes_usize() as u8;
            let off = l.fields.offset(0).bytes_usize();
            let enc = match tag_encoding {
                TagEncoding::Direct => Enc::Direct(discriminants(cx, t)?.iter().map(|d| trunc(*d, size)).collect()),
                TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => Enc::Niche {
                    untagged: untagged_variant.0 as u32,
                    first: niche_variants.start.0 as u32,
                    last: niche_variants.last.0 as u32,
                    start: *niche_start,
                },
            };
            Tag { off, size, enc }
        }
    })
}
pub fn discriminants<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Vec<u128>> {
    let TyKind::Adt(a, _) = t.kind() else { return Ok(vec![0]) };
    let hir_def::AdtId::EnumId(e) = a.def_id() else { return Ok(vec![0]) };
    e.enum_variants(cx.db)
        .variants
        .values()
        .map(|v| cx.db.const_eval_discriminant(v.0).map(|d| d as u128).map_err(|e| format!("discriminant: {e:?}")))
        .collect()
}
pub fn trunc(v: u128, size: u8) -> u128 {
    if size >= 16 { v } else { v & ((1u128 << (size as u32 * 8)) - 1) }
}

pub fn num<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Num> {
    Ok(match t.kind() {
        TyKind::Int(_) => Num { kind: Kind::I, size: cx.size(t)? as u8 },
        TyKind::Float(_) => Num { kind: Kind::F, size: cx.size(t)? as u8 },
        TyKind::RawPtr(..) | TyKind::Ref(..) if cx.size(t)? == 16 => Num { kind: Kind::Fat, size: 16 },
        _ => {
            let n = cx.size(t)?;
            if n > 16 {
                bail!("scalar expected: {t:?}")
            }
            Num { kind: Kind::U, size: n as u8 }
        }
    })
}

/// What does the call of `f` with these types correspond to?
pub fn resolve<'db>(cx: &Cx<'db>, f: FunctionId, ga: GenericArgs<'db>) -> Res<To<'db>> {
    let li = cx.it().lang_items();
    // `drop_glue` has an empty body in the library: the compiler replaces it.
    let fname = FunctionSignature::of(cx.db, f).name.as_str().to_owned();
    let is_core = || f.lookup(cx.db).module(cx.db).krate(cx.db).data(cx.db).origin.is_lang();
    if (Some(f) == li.DropInPlace || fname == "drop_glue" && is_core())
        && let Some(t) = ga.as_slice()[0].ty()
    {
        return Ok(To::Inst(Inst::Drop(t)));
    }
    if is_dyn_method(cx.it(), cx.env.param_env, f, ga).is_some() {
        return Ok(To::Dyn);
    }
    // Wrapper of `const_panic!`: rust-analyzer does not resolve its body, which only panics.
    if fname == "do_panic" && is_core() {
        return Ok(To::Panic("panic of the standard library"));
    }
    let container = f.lookup(cx.db).container;
    if let ItemContainerId::TraitId(t) = container {
        let self_ty = ga.as_slice()[0].expect_ty();
        let by_value = Some(t) == li.FnOnce || Some(t) == li.AsyncFnOnce;
        let call = by_value || [li.FnMut, li.Fn, li.AsyncFnMut, li.AsyncFn].contains(&Some(t));
        if call
            && matches!(
                self_ty.kind(),
                TyKind::Closure(..) | TyKind::CoroutineClosure(..) | TyKind::FnDef(..) | TyKind::FnPtr(..)
            )
        {
            let args = ga.as_slice()[1].expect_ty();
            if let TyKind::CoroutineClosure(..) = self_ty.kind() {
                let kind = if by_value {
                    ClosureKind::FnOnce
                } else if Some(t) == li.Fn || Some(t) == li.AsyncFn {
                    ClosureKind::Fn
                } else {
                    ClosureKind::FnMut
                };
                return Ok(To::Inst(Inst::CallShim {
                    self_ty,
                    args,
                    ret: crate::coroutine::called(cx, self_ty, kind)?,
                    by_value,
                }));
            }
            let sig = match self_ty.kind() {
                TyKind::Closure(_, a) => a.as_closure().sig(),
                _ => self_ty.callable_sig(cx.it()).ok_or("call signature")?,
            };
            return Ok(To::Inst(Inst::CallShim { self_ty, args, ret: cx.open(sig).output(), by_value }));
        }
        if Some(f) == li.FuturePoll
            && let Some((c, m, a)) = crate::coroutine::of(self_ty)
        {
            return Ok(To::Inst(Inst::Poll(c, m, a)));
        }
        let (g, gargs) = cx.db.lookup_impl_method(cx.env, f, ga);
        let (g, gargs) = match g {
            Either::Left(g) if g == f => match cx.parent_impl(t, f, ga) {
                Some((g, a)) => (Either::Left(g), a),
                None => (Either::Left(g), gargs),
            },
            g => (g, gargs),
        };
        // `Drop::drop` has an empty body in the library. If the type has its own, not to find it means that rust-analyzer did
        // not understand the arguments of the type.
        if Some(t) == li.Drop
            && g == Either::Left(f)
            && let TyKind::Adt(a, _) = self_ty.kind()
            && let Some(i) = cx.db.destructor(a.def_id())
            && i.impl_items(cx.db).items.iter().any(|(n, _)| n.as_str() == "drop")
        {
            bail!("`Drop` not found for {self_ty:?}");
        }
        let gargs = cx.norm(gargs);
        let method = FunctionSignature::of(cx.db, f).name.as_str().to_owned();
        let derived = |k| Ok(To::Inst(Inst::Derive(k, f, self_ty, ga)));
        match g {
            Either::Right(_) => {
                return derived(match method.as_str() {
                    "clone" => Derived::Clone,
                    "default" => Derived::Default,
                    "fmt" => Derived::Debug,
                    "hash" => Derived::Hash,
                    "cmp" => Derived::Cmp,
                    "partial_cmp" => Derived::PartialCmp,
                    "eq" => Derived::Eq,
                    m => bail!("derive of {m}"),
                });
            }
            Either::Left(g) if g == f && !FunctionSignature::of(cx.db, f).has_body() => {
                if method == "clone" {
                    return derived(Derived::Clone);
                }
                // `FnPtr`, that the compiler implements for all function pointers.
                if [li.FnPtrAsPtr, li.FnPtrFromPtr].contains(&Some(f)) {
                    return Ok(To::Native(f, ga));
                }
                bail!("no implementation of {method} for {self_ty:?}")
            }
            Either::Left(g) => return Ok(To::Inst(Inst::Fn(g, gargs))),
        }
    }
    if let ItemContainerId::ExternBlockId(_) = container {
        match fname.as_str() {
            "panic_impl" => {
                return crate::find::function(cx.db, LangCrateOrigin::Std, &["panicking", "panic_handler"])
                    .map(|f| To::Inst(Inst::Fn(f, GenericArgs::empty())))
                    .ok_or_else(|| "panic_handler not found".into());
            }
            "__rust_start_panic" => return Ok(To::Inst(Inst::StartPanic)),
            _ => {}
        }
    }
    let sig = FunctionSignature::of(cx.db, f);
    if FunctionSignature::is_intrinsic(cx.db, f)
        || matches!(container, ItemContainerId::ExternBlockId(_))
        || !sig.has_body()
    {
        return Ok(To::Native(f, ga));
    }
    // Functions created by `syscall!`, or that use `dlsym!`: rust-analyzer loses nested macros.
    if is_core()
        && (matches!(fname.as_str(), "min_stack_size" | "__cpuid" | "__cpuid_count" | "_xgetbv")
            || crate::find::made_by(cx.db, f, "syscall"))
    {
        return Ok(To::Native(f, ga));
    }
    // System calls in assembly, without going through the libc.
    if intrinsics::raw_syscall(&fname)
        && f.krate(cx.db)
            .extra_data(cx.db)
            .display_name
            .as_ref()
            .is_some_and(|n| n.canonical_name().as_str() == "rustix")
    {
        return Ok(To::Native(f, ga));
    }
    Ok(To::Inst(Inst::Fn(f, ga)))
}

/// Jumps that close a loop: (origin, head).
fn back_edges(body: &Body<'_>) -> Vec<(Block, Block)> {
    let succ = |b: Block| body.blocks[b as usize].term.succ();
    let (mut state, mut out) = (vec![0u8; body.blocks.len()], vec![]);
    let mut todo = vec![(0, succ(0))];
    state[0] = 1;
    while let Some((b, v)) = todo.last_mut() {
        let b = *b;
        match v.pop() {
            Some(t) => match state[t as usize] {
                0 => {
                    state[t as usize] = 1;
                    todo.push((t, succ(t)));
                }
                1 => out.push((b, t)),
                _ => {}
            },
            None => {
                state[b as usize] = 2;
                todo.pop();
            }
        }
    }
    out
}

struct Gen<'m, 'db> {
    m: &'m Machine<'db>,
    cx: &'m Cx<'db>,
    ga: GenericArgs<'db>,
    tys: Vec<Ty<'db>>,
    offs: Vec<u32>,
    ops: Vec<Op<'db>>,
    /// Panics of the checks, and number of the first of their blocks.
    cold: Vec<(Check, u32, At)>,
    blocks: usize,
    /// Register that receives the location of the caller (`#[track_caller]`).
    caller: Option<u32>,
    owner: Option<hir_ty::InferBodyId<'db>>,
}

pub fn generate<'db>(
    m: &Machine<'db>,
    inst: Inst<'db>,
    body: &Body<'db>,
    ga: GenericArgs<'db>,
    name: String,
) -> Res<Code<'db>> {
    let cx = &m.cx;
    for (want, got) in &body.same {
        let (want, got) = (cx.subst(*want, ga), cx.subst(*got, ga));
        if cx.erase(want) != cx.erase(got) {
            bail!("inconsistent types: expected {want:?}, found {got:?}");
        }
    }
    let tys: Vec<Ty<'db>> = body.locals.iter().map(|t| cx.subst(*t, ga)).collect();
    for t in &tys {
        cx.rec.push(|| crate::depend::Raw::Ty(*t));
    }
    let (mut at, mut align) = (0usize, 16usize);
    let mut offs = vec![];
    for t in &tys {
        // A register whose type is unsized or unknown cannot be used by any instruction that is reached.
        let (s, a) = match cx.layout(*t) {
            Ok(l) if l.is_sized() => (l.size.bytes_usize(), l.align.bytes() as usize),
            Ok(_) => (0, 1),
            Err(e) if matches!(t.kind(), TyKind::Error(_)) || offs.is_empty() => return Err(e),
            Err(_) => (0, 1),
        };
        align = align.max(a);
        at = at.next_multiple_of(a);
        offs.push(at as u32);
        at += s;
    }
    let caller = matches!(inst, Inst::Fn(f, _) if m.tracked(f)).then(|| {
        let o = at.next_multiple_of(8);
        at = o + 8;
        o as u32
    });
    let owner = match inst {
        Inst::Fn(f, _) => Some(DefWithBodyId::FunctionId(f).into()),
        Inst::Const(c, _) => Some(DefWithBodyId::ConstId(c).into()),
        Inst::Static(s) => Some(DefWithBodyId::StaticId(s).into()),
        Inst::Inline(o, ..) => Some(o),
        Inst::Closure(c, _) => Some(c.loc(cx.db).owner),
        Inst::Poll(c, ..) => Some(c.loc(cx.db).owner),
        Inst::Drop(t) => crate::coroutine::of(t).map(|c| c.0.loc(cx.db).owner),
        _ => None,
    };
    let mut g = Gen { m, cx, ga, tys, offs, ops: vec![], cold: vec![], blocks: body.blocks.len(), caller, owner };
    let mut starts = vec![];
    for b in &body.blocks {
        starts.push(g.ops.len() as u32);
        let done = b.stmts.iter().try_for_each(|s| g.stmt(s)).and_then(|()| g.term(&b.term));
        if let Err(e) = done {
            g.ops.push(Op::Trap(e));
        }
    }
    for i in 0..g.cold.len() {
        let (check, unwind, at) = g.cold[i];
        starts.push(g.ops.len() as u32);
        if let Err(e) = g.panic_call(check, unwind, at, (g.blocks + 2 * i + 1) as u32) {
            g.ops.push(Op::Trap(e));
        }
        starts.push(g.ops.len() as u32);
        g.ops.push(Op::Unreachable);
    }
    for (b, t) in back_edges(body) {
        let end = starts.get(b as usize + 1).map_or(g.ops.len(), |e| *e as usize);
        if let Some(op @ Op::Jump(_)) = g.ops.get_mut(end - 1)
            && matches!(op, Op::Jump(x) if *x == t)
        {
            *op = Op::Loop(t);
        }
    }
    for op in &mut g.ops {
        op.jumps(&mut |b, _| {
            if *b != NONE {
                *b = starts[*b as usize];
            }
        });
    }
    if crate::ty::has_future(g.tys[0]) {
        m.entry(inst).gives.set(Some(g.tys[0]));
    }
    let mut args = (1..=body.args).map(|i| Ok((g.offs[i], cx.size(g.tys[i])?))).collect::<Res<Vec<_>>>()?;
    args.extend(caller.map(|c| (c, 8)));
    let ret = cx.size(g.tys[0])?;
    let mut locals: Vec<(u32, u32)> = g
        .offs
        .iter()
        .enumerate()
        .filter_map(|(i, o)| {
            let e = g.offs.get(i + 1).copied().or(caller).unwrap_or(at as u32);
            (e > *o).then_some((*o, e - o))
        })
        .collect();
    locals.extend(caller.map(|c| (c, 8)));
    locals.sort();
    // The result of a constant can contain the address of one of its temporaries, which rustc then extends forever:
    // `&[NAME.as_str()]` in a static.
    let keep = body.keep
        || matches!(inst, Inst::Const(..) | Inst::Static(_) | Inst::Inline(..))
            && body
                .blocks
                .iter()
                .flat_map(|b| &b.stmts)
                .any(|s| matches!(&s.rv, Rvalue::Addr(p) if !p.proj.iter().any(|p| matches!(p, Proj::Deref))));
    Ok(Code {
        keep,
        starts,
        locals,
        ops: g.ops,
        frame: at.next_multiple_of(16).max(16),
        align,
        args,
        ret,
        name,
        ..Default::default()
    })
}

impl<'db> Gen<'_, 'db> {
    fn place(&self, p: &Place) -> Res<(Lp, Ty<'db>)> {
        let mut t = self.tys[p.local as usize];
        let (mut base, mut steps) = (self.offs[p.local as usize], vec![]);
        for x in &p.proj {
            let nt = self.cx.proj_ty(t, x)?;
            let mut off = |o: usize, steps: &mut Vec<Step>| match steps.last_mut() {
                None => base += o as u32,
                Some(Step::Off(n)) => *n += o,
                _ => {
                    if o != 0 {
                        steps.push(Step::Off(o));
                    }
                }
            };
            match *x {
                Proj::Deref => steps.push(if self.cx.tail(nt).is_some() { Step::DerefFat } else { Step::Deref }),
                Proj::Field(v, i) => {
                    let o = self.field_off(t, v, i)?;
                    if self.cx.tail(t).is_some_and(|t| matches!(t.kind(), TyKind::Dynamic(..)))
                        && self.cx.tail(nt).is_some()
                    {
                        steps.push(Step::DynOff(o));
                    } else {
                        off(o, &mut steps);
                    }
                }
                Proj::Index(l) => steps.push(Step::Index { local: self.offs[l as usize], stride: self.cx.size(nt)? }),
                Proj::ConstIndex { offset, from_end: false } => off(offset as usize * self.cx.size(nt)?, &mut steps),
                Proj::ConstIndex { offset, from_end: true } => {
                    steps.push(Step::FromEnd { offset: offset as usize, stride: self.cx.size(nt)? });
                }
                Proj::Subslice { from, to } => {
                    let stride = self.cx.size(self.cx.proj_ty(t, &Proj::ConstIndex { offset: 0, from_end: false })?)?;
                    if t.is_array() {
                        off(from as usize * stride, &mut steps);
                    } else {
                        steps.push(Step::Sub { from: from as usize, cut: (from + to) as usize, stride });
                    }
                }
            }
            t = nt;
        }
        Ok((Lp { base, steps: steps.into() }, t))
    }
    fn field_off(&self, t: Ty<'db>, v: Option<u32>, i: u32) -> Res<usize> {
        field_off(self.cx, t, v, i)
    }
    fn at(d: &Lp, o: usize) -> Lp {
        let mut d = d.clone();
        if d.steps.is_empty() {
            d.base += o as u32;
        } else if o != 0 {
            let mut s = d.steps.to_vec();
            s.push(Step::Off(o));
            d.steps = s.into();
        }
        d
    }
    fn val(&self, o: &Operand<'db>) -> Res<(Val, Ty<'db>)> {
        Ok(match o {
            Operand::Copy(p) | Operand::Move(p) => {
                let (p, t) = self.place(p)?;
                (Val::P(p), t)
            }
            Operand::Const(c, t) => {
                let t = self.cx.subst(*t, self.ga);
                (
                    match c {
                        Const::Bits(b) => Val::c(trunc(*b, self.cx.size(t)?.min(16) as u8)),
                        Const::Zst => Val::c(0),
                        Const::Str(s) => {
                            let (p, n) = (self.m.leak(s) as u128, s.len() as u128);
                            if self.cx.size(t)? == 16 { Val::c(p | n << 64) } else { Val::c(p) }
                        }
                        Const::Item(c, a) => {
                            let (c, a) = lookup_impl_const(
                                &self.cx.infcx,
                                self.cx.env.param_env,
                                *c,
                                self.cx.subst(*a, self.ga),
                            );
                            Val::M(self.m.constant(Inst::Const(c, self.cx.norm(a)))?)
                        }
                        Const::Static(s) if StaticSignature::of(self.cx.db, *s).flags.contains(StaticFlags::EXTERN) => {
                            Val::c(self.m.extern_static(*s)? as u128)
                        }
                        Const::Static(s) => Val::c(self.m.constant(Inst::Static(*s))? as u128),
                        Const::Inline(o, e) => Val::M(self.m.constant(Inst::Inline(*o, *e, false, self.ga))?),
                        Const::Promoted(o, e) => Val::c(self.m.constant(Inst::Inline(*o, *e, true, self.ga))? as u128),
                        Const::Offset(t, names) => {
                            let (mut t, mut off) = (self.cx.subst(*t, self.ga), 0);
                            let mut names = names.iter();
                            while let Some(n) = names.next() {
                                let mut variant = None;
                                let (i, next) = match t.kind() {
                                    TyKind::Tuple(ts) => {
                                        let i = n.parse::<usize>().map_err(|e| e.to_string())?;
                                        (i as u32, ts.as_slice()[i])
                                    }
                                    TyKind::Adt(a, args) => {
                                        let (v, n): (VariantId, _) = match a.def_id() {
                                            hir_def::AdtId::StructId(s) => (s.into(), n),
                                            hir_def::AdtId::UnionId(u) => (u.into(), n),
                                            // `Some.0`: the variant, then its field.
                                            hir_def::AdtId::EnumId(e) => {
                                                let v = e
                                                    .enum_variants(self.cx.db)
                                                    .variant(&crate::ty::name(n))
                                                    .ok_or("unknown offset_of! variant")?;
                                                variant = Some(v.index(self.cx.db) as u32);
                                                (v.into(), names.next().ok_or("offset_of! of a variant")?)
                                            }
                                        };
                                        let i = v
                                            .fields(self.cx.db)
                                            .field(&crate::ty::name(n))
                                            .ok_or("unknown offset_of! field")?
                                            .into_raw()
                                            .into_u32();
                                        (i, self.cx.field_of(v, i, args))
                                    }
                                    k => bail!("offset_of! on {k:?}"),
                                };
                                off += self.field_off(t, variant, i)?;
                                t = next;
                            }
                            Val::c(off as u128)
                        }
                        Const::Param(c) => {
                            let c = self.cx.subst(*c, self.ga);
                            match c.kind() {
                                ConstKind::Value(v) => Val::c(v.value.inner().to_leaf().to_bits_unchecked()),
                                _ => Val::c(self.cx.len(c)? as u128),
                            }
                        }
                    },
                    t,
                )
            }
        })
    }
    fn num(&self, t: Ty<'db>) -> Res<Num> {
        num(self.cx, t)
    }

    fn stmt(&mut self, s: &Stmt<'db>) -> Res<()> {
        let (d, dt) = self.place(&s.dest)?;
        if let Rvalue::Use(Operand::Const(Const::Static(x), _)) = &s.rv
            && crate::find::static_info(self.cx.db, *x).thread_local
        {
            let p = self.m.constant(Inst::Static(*x))?;
            let l = self.cx.layout(self.cx.deref_ty(dt)?)?;
            let l = std::alloc::Layout::from_size_align(l.size.bytes_usize().max(1), l.align.bytes() as usize)
                .map_err(|e| e.to_string())?;
            let m = crate::interp::Handle::new(self.m);
            self.ops.push(Op::Native {
                f: std::rc::Rc::new(move |_, d| unsafe {
                    *(d as *mut *mut u8) = m.get().local(p, l);
                    Ok(())
                }),
                args: [].into(),
                sizes: [].into(),
                d,
                ret: 8,
                direct: None,
            });
            return Ok(());
        }
        let op = match &s.rv {
            Rvalue::Use(o) => {
                let (s, _) = self.val(o)?;
                Op::Copy { d, s, n: self.cx.size(dt)? }
            }
            Rvalue::Addr(p) => {
                let (p, t) = self.place(p)?;
                Op::Addr { d, p, fat: self.cx.tail(t).is_some() }
            }
            Rvalue::Bin(op, a, b) => {
                let ((a, t), (b, u)) = (self.val(a)?, self.val(b)?);
                Op::Bin { op: *op, t: self.num(t)?, u: self.num(u)?, d, a, b }
            }
            Rvalue::Checked(op, a, b) => {
                let ((a, t), (b, u)) = (self.val(a)?, self.val(b)?);
                Op::Checked {
                    op: *op,
                    t: self.num(t)?,
                    u: self.num(u)?,
                    f: Self::at(&d, self.field_off(dt, None, 1)?),
                    d: Self::at(&d, self.field_off(dt, None, 0)?),
                    a,
                    b,
                }
            }
            Rvalue::BytesEq(a, b) => {
                let ((a, t), (b, _)) = (self.val(a)?, self.val(b)?);
                let len = match self.cx.deref_ty(t)?.kind() {
                    TyKind::Array(_, n) => Some(self.cx.len(n)? as usize),
                    _ => None,
                };
                Op::BytesEq { d, a, b, len }
            }
            Rvalue::Un(op, a) => {
                let (a, t) = self.val(a)?;
                let mut n = self.num(t)?;
                if t.is_bool() {
                    n.size = 0;
                }
                Op::Un { op: *op, t: n, d, a }
            }
            Rvalue::Cast(k, a) => {
                let (a, t) = self.val(a)?;
                return self.cast(*k, d, dt, a, t);
            }
            Rvalue::Aggregate(None, os) if crate::coroutine::of(dt).is_some() => {
                // A future never started: its captures, and state 0.
                let (up, at) = (self.cx.field_ty(dt, None, UPVARS)?, self.field_off(dt, None, UPVARS)?);
                for (i, o) in os.iter().enumerate() {
                    let (s, t) = self.val(o)?;
                    let n = self.cx.size(t)?;
                    if n != 0 {
                        self.ops.push(Op::Copy { d: Self::at(&d, at + self.field_off(up, None, i as u32)?), s, n });
                    }
                }
                Op::Copy { d: Self::at(&d, self.field_off(dt, None, STATE)?), s: Val::c(0), n: 4 }
            }
            Rvalue::Aggregate(v, os) => {
                let variant = match v {
                    Some(VariantId::EnumVariantId(v)) => Some(v.index(self.cx.db) as u32),
                    _ => None,
                };
                for (i, o) in os.iter().enumerate() {
                    let (s, t) = self.val(o)?;
                    let n = self.cx.size(t)?;
                    let o = if dt.is_array() { i * n } else { self.field_off(dt, variant, i as u32)? };
                    if n != 0 {
                        self.ops.push(Op::Copy { d: Self::at(&d, o), s, n });
                    }
                }
                let Some(variant) = variant else { return Ok(()) };
                let tag = tag_of(self.cx, dt, self.cx.layout(dt)?)?;
                if let Enc::Single(_) = tag.enc {
                    return Ok(());
                }
                Op::SetTag { d, tag: Box::new(tag), variant }
            }
            Rvalue::Union(i, o) => {
                let (s, t) = self.val(o)?;
                Op::Copy { d: Self::at(&d, self.field_off(dt, None, *i)?), s, n: self.cx.size(t)? }
            }
            Rvalue::Repeat(o) => {
                let TyKind::Array(_, n) = dt.kind() else { bail!("repetition") };
                let count = self.cx.len(n)? as usize;
                if count == 0 {
                    return Ok(());
                }
                let (s, t) = self.val(o)?;
                Op::Repeat { d, s, n: self.cx.size(t)?, count }
            }
            Rvalue::Variant(p) | Rvalue::Discr(p) => {
                let (p, t) = self.place(p)?;
                let tag = Box::new(tag_of(self.cx, t, self.cx.layout(t)?)?);
                let discr = if let Rvalue::Discr(_) = s.rv { Some(discriminants(self.cx, t)?.into()) } else { None };
                Op::Variant { d, p, tag, discr, size: self.cx.size(dt)? as u8 }
            }
            Rvalue::Len(p) => {
                let (p, t) = self.place(p)?;
                let fixed = match t.kind() {
                    TyKind::Array(_, n) => Some(self.cx.len(n)? as usize),
                    _ => None,
                };
                Op::Len { d, p, fixed }
            }
        };
        if !matches!(op, Op::Copy { n: 0, .. }) {
            self.ops.push(op);
        }
        Ok(())
    }

    fn cast(&mut self, k: Cast, d: Lp, to: Ty<'db>, a: Val, from: Ty<'db>) -> Res<()> {
        let op = match k {
            Cast::Bits => Op::Copy { d, s: a, n: self.cx.size(to)? },
            Cast::FnPtr => {
                let e = match from.kind() {
                    TyKind::FnDef(def, ga) => match def.0 {
                        CallableDefId::FunctionId(f) => match resolve(self.cx, f, ga)? {
                            To::Inst(i) => i,
                            To::Native(f, _) => {
                                let p = self.symbol(f)?;
                                self.ops.push(Op::Copy { d, s: Val::c(p as u128), n: 8 });
                                return Ok(());
                            }
                            _ => bail!("pointer to a virtual function"),
                        },
                        CallableDefId::StructId(s) => self.ctor(s.into(), from)?,
                        CallableDefId::EnumVariantId(v) => self.ctor(v.into(), from)?,
                    },
                    TyKind::Closure(..) => Inst::ClosurePtr(from),
                    k => bail!("function pointer from {k:?}"),
                };
                {
                    let p = self.m.pointer(self.m.entry(e), || crate::ffi::sig_of(self.cx, to));
                    Op::Copy { d, s: Val::c(p as u128), n: 8 }
                }
            }
            Cast::Unsize => return self.unsize(d, to, a, from),
            Cast::As => {
                let (f, t) = (self.num(from)?, self.num(to)?);
                match (f.kind, t.kind) {
                    (Kind::Fat, Kind::Fat) => Op::Copy { d, s: a, n: 16 },
                    // A wide pointer loses its metadata.
                    (Kind::Fat, _) => Op::Copy { d, s: a, n: t.size.min(8) as usize },
                    _ => Op::Conv { from: f, to: t, d, a },
                }
            }
        };
        self.ops.push(op);
        Ok(())
    }
    fn ctor(&self, v: VariantId, f: Ty<'db>) -> Res<Inst<'db>> {
        let sig = f.callable_sig(self.cx.it()).ok_or("constructor signature")?;
        Ok(Inst::Ctor(v, self.cx.open(sig).output()))
    }
    fn unsize(&mut self, d: Lp, to: Ty<'db>, a: Val, from: Ty<'db>) -> Res<()> {
        let ptr = |t: Ty<'db>| match t.kind() {
            TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) => Some(t),
            _ => None,
        };
        if let (Some(f), Some(t)) = (ptr(from), ptr(to)) {
            if self.cx.tail(f).is_some() {
                self.ops.push(Op::Copy { d, s: a, n: 16 });
                return Ok(());
            }
            let meta = self.meta(self.cx.norm(f), self.cx.norm(t))?;
            self.ops.push(Op::Fatten { d, s: a, meta });
            return Ok(());
        }
        if let (TyKind::Pat(f, _), TyKind::Pat(t, _)) = (from.kind(), to.kind()) {
            return self.unsize(d, t, a, f);
        }
        // Smart pointer: same struct, a single field changes.
        let (TyKind::Adt(x, fa), TyKind::Adt(_, ta)) = (from.kind(), to.kind()) else {
            bail!("conversion {from:?} -> {to:?}")
        };
        let v = self.cx.variant(x.def_id(), None)?;
        let Val::P(s) = a else { bail!("conversion of a constant") };
        for i in 0..self.cx.field_count(v) {
            let (f, t) = (self.cx.field_of(v, i, fa), self.cx.field_of(v, i, ta));
            let n = self.cx.size(f)?;
            if n == 0 {
                continue;
            }
            let (fd, fs) =
                (Self::at(&d, self.field_off(to, None, i)?), Val::P(Self::at(&s, self.field_off(from, None, i)?)));
            if f == t {
                self.ops.push(Op::Copy { d: fd, s: fs, n });
            } else {
                self.unsize(fd, t, fs, f)?;
            }
        }
        Ok(())
    }
    fn meta(&self, from: Ty<'db>, to: Ty<'db>) -> Res<usize> {
        Ok(match (from.kind(), to.kind()) {
            (TyKind::Array(_, n), TyKind::Slice(_)) => self.cx.len(n)? as usize,
            (_, TyKind::Dynamic(..)) => {
                self.m.note_object(from, to);
                self.m.vtable(from)? as usize
            }
            (TyKind::Adt(a, fa), TyKind::Adt(_, ta)) => {
                let v = self.cx.variant(a.def_id(), None)?;
                let i = self.cx.field_count(v) - 1;
                self.meta(self.cx.field_of(v, i, fa), self.cx.field_of(v, i, ta))?
            }
            _ => bail!("metadata from {from:?} to {to:?}"),
        })
    }

    fn term(&mut self, t: &Term<'db>) -> Res<()> {
        let u = |b: &Option<Block>| b.unwrap_or(NONE);
        let op = match t {
            Term::Goto(b) => Op::Jump(*b),
            Term::Switch { op, cases, other } => {
                let (a, t) = self.val(op)?;
                Op::Switch { a, t: self.num(t)?, cases: cases.clone().into(), other: *other }
            }
            Term::Assert { cond, expected, check, target, unwind, at } => {
                let a = self.val(cond)?.0;
                // Two blocks per check, added at the end: the call that panics, and its impossible continuation.
                let fail = (self.blocks + 2 * self.cold.len()) as u32;
                self.cold.push((*check, u(unwind), *at));
                self.ops.push(Op::Assert { a, expected: *expected, fail });
                Op::Jump(*target)
            }
            Term::Raise(o) => Op::Raise { a: self.val(o)?.0, unwind: NONE },
            Term::Return => Op::Return,
            Term::Yield { .. } => bail!("suspension outside a future"),
            Term::Resume => Op::Resume,
            Term::Unreachable => Op::Unreachable,
            Term::Drop { place, target, unwind } => {
                let (p, t) = self.place(place)?;
                if !self.cx.needs_drop(t) {
                    Op::Jump(*target)
                } else {
                    let e =
                        if matches!(t.kind(), TyKind::Dynamic(..)) { None } else { Some(self.m.entry(Inst::Drop(t))) };
                    Op::DropAt { e, p, next: *target, unwind: u(unwind) }
                }
            }
            Term::Call { func, args, dest, target, unwind, at } => {
                let (d, dt) = self.place(dest)?;
                let vals = args.iter().map(|a| self.val(a)).collect::<Res<Vec<_>>>()?;
                let tys: Vec<Ty<'db>> = vals.iter().map(|v| v.1).collect();
                let args: Box<[Val]> = vals.into_iter().map(|v| v.0).collect();
                // A `dyn` passed by value has no size: its method receives its address.
                let size = |t: Ty<'db>| if self.cx.tail(t).is_some() { Ok(0) } else { self.cx.size(t) };
                let sizes = tys.iter().map(|t| Ok(size(*t)? as u32)).collect::<Res<Box<[u32]>>>()?;
                let ret = size(dt)?;
                let (next, unwind) = (*target, u(unwind));
                let to = match func {
                    Callee::Ptr(f) => {
                        let (f, t) = self.val(f)?;
                        let sig = std::rc::Rc::new(crate::ffi::sig_of(self.cx, t));
                        self.ops.push(Op::CallPtr {
                            f: Box::new(f),
                            seen: Default::default(),
                            args,
                            sizes,
                            ret,
                            d,
                            next,
                            unwind,
                            sig,
                        });
                        return Ok(());
                    }
                    Callee::Inst(i) => To::Inst(self.inst(i)),
                    Callee::Fn(f, ga) => {
                        let ga = self.cx.subst(*ga, self.ga);
                        match resolve(self.cx, *f, ga)? {
                            To::Dyn => {
                                let by_value = matches!(tys[0].kind(), TyKind::Dynamic(..));
                                self.m.note_virtual(*f, ga);
                                self.ops.push(Op::CallDyn(Box::new(Dyn {
                                    f: *f,
                                    ga,
                                    args,
                                    sizes,
                                    ret,
                                    by_value,
                                    d,
                                    next,
                                    unwind,
                                    seen: Default::default(),
                                })));
                                return Ok(());
                            }
                            t => t,
                        }
                    }
                };
                match to {
                    To::Dyn => unreachable!(),
                    To::Panic(text) => {
                        let f = self.cx.it().lang_items().Panic.ok_or("core::panicking::panic not found")?;
                        let s = Val::c(self.m.leak(text.as_bytes()) as u128 | (text.len() as u128) << 64);
                        self.call_fn(f, vec![(s, 16)], next, unwind, *at);
                        return Ok(());
                    }
                    To::Inst(i) => {
                        if let Inst::Drop(t) = i {
                            // `drop_in_place(p)`: the glue, or that of the vtable.
                            if !self.cx.needs_drop(t) {
                                self.ops.push(Op::Jump(next));
                                return Ok(());
                            }
                            if matches!(t.kind(), TyKind::Dynamic(..)) {
                                let Val::P(p) = &args[0] else { bail!("drop_in_place of a constant") };
                                let mut steps = p.steps.to_vec();
                                steps.push(Step::DerefFat);
                                self.ops.push(Op::DropAt {
                                    e: None,
                                    p: Lp { base: p.base, steps: steps.into() },
                                    next,
                                    unwind,
                                });
                                return Ok(());
                            }
                        }
                        let (mut args, mut sizes) = (args.into_vec(), sizes.into_vec());
                        if let Inst::Fn(f, _) = i
                            && self.m.tracked(f)
                        {
                            args.push(self.location(*at));
                            sizes.push(8);
                        }
                        Op::Call { e: self.m.entry(i), args: args.into(), sizes: sizes.into(), ret, d, next, unwind }
                    }
                    To::Native(f, ga) => {
                        let sig = FunctionSignature::of(self.cx.db, f);
                        let n = sig.name.as_str().to_owned();
                        // A C function is known by its symbol, and may have the name of an intrinsic: `offset`, `copy`…
                        let extern_block = matches!(f.lookup(self.cx.db).container, ItemContainerId::ExternBlockId(_));
                        let n = if extern_block { crate::find::symbol(self.cx.db, f, &n) } else { n };
                        let ours = !extern_block || intrinsics::intercepted(&n);
                        match n.as_str() {
                            _ if !ours => {}
                            "caller_location" => {
                                let m = crate::interp::Handle::new(self.m);
                                let f: NativeFn = std::rc::Rc::new(move |a, d| m.get().fill_location(a[0], d));
                                self.ops.push(Op::Native {
                                    f,
                                    args: [self.location(*at)].into(),
                                    sizes: [8].into(),
                                    d,
                                    ret,
                                    direct: None,
                                });
                                self.ops.push(Op::Jump(next));
                                return Ok(());
                            }
                            "catch_unwind" => {
                                self.ops.push(Op::Catch { args, d, next });
                                return Ok(());
                            }
                            "const_eval_select" => {
                                let i = Inst::CallShim { self_ty: tys[2], args: tys[0], ret: dt, by_value: true };
                                self.ops.push(Op::Call {
                                    e: self.m.entry(i),
                                    args: Box::new([args[2].clone(), args[0].clone()]),
                                    sizes: Box::new([sizes[2], sizes[0]]),
                                    ret,
                                    d,
                                    next,
                                    unwind,
                                });
                                return Ok(());
                            }
                            _ => {}
                        }
                        if ours && let Some(ops) = intrinsics::simple(self.m, &n, ga, &args, &tys, &d, dt)? {
                            self.ops.extend(ops);
                            self.ops.push(Op::Jump(next));
                            return Ok(());
                        }
                        match if ours { intrinsics::native(self.m, &n, ga, &tys, dt)? } else { None } {
                            Some(f) => {
                                self.ops.push(Op::Native {
                                    f,
                                    args,
                                    sizes,
                                    d,
                                    ret,
                                    direct: intrinsics::direct(self.cx, &n, ga)?,
                                });
                                Op::Jump(next)
                            }
                            None if sig.has_body() && FunctionSignature::is_intrinsic(self.cx.db, f) => {
                                Op::Call { e: self.m.entry(Inst::Fn(f, ga)), args, sizes, ret, d, next, unwind }
                            }
                            // Processor instruction: only its `link_name` identifies it.
                            None if n.starts_with("llvm.") => {
                                let Some(f) = crate::simd::sse(&n) else { bail!("unsupported instruction {n}") };
                                self.ops.push(Op::Native { f, args, sizes, d, ret, direct: None });
                                Op::Jump(next)
                            }
                            None => {
                                let target = self.symbol(f)?;
                                let s = crate::ffi::Sig::new(self.cx, &tys, dt, false)?;
                                let m = crate::interp::Handle::new(self.m);
                                self.ops.push(Op::Native {
                                    f: std::rc::Rc::new(move |a, d| unsafe { s.call(m, target, a, d) }),
                                    args,
                                    sizes,
                                    d,
                                    ret,
                                    direct: None,
                                });
                                Op::Jump(next)
                            }
                        }
                    }
                }
            }
        };
        self.ops.push(op);
        Ok(())
    }
    fn symbol(&self, f: FunctionId) -> Res<usize> {
        self.m.extern_fn(f)
    }
    /// Location given to a call: that of our caller if we are `#[track_caller]`.
    fn location(&self, at: At) -> Val {
        match (self.caller, self.owner, at) {
            (Some(c), ..) => Val::P(Lp { base: c, steps: [].into() }),
            (_, Some(o), Some(e)) => Val::c(self.m.location(o, e) as u128),
            _ => Val::c(0),
        }
    }
    fn call_fn(&mut self, f: FunctionId, args: Vec<(Val, u32)>, next: u32, unwind: u32, at: At) {
        let (mut args, mut sizes): (Vec<Val>, Vec<u32>) = args.into_iter().unzip();
        if self.m.tracked(f) {
            args.push(self.location(at));
            sizes.push(8);
        }
        self.ops.push(Op::Call {
            e: self.m.entry(Inst::Fn(f, GenericArgs::empty())),
            args: args.into(),
            sizes: sizes.into(),
            d: Lp { base: 0, steps: [].into() },
            ret: 0,
            next,
            unwind,
        });
    }
    fn panic_call(&mut self, check: Check, unwind: u32, at: At, next: u32) -> Res<()> {
        let slot = |l: Local| (Val::P(Lp { base: self.offs[l as usize], steps: [].into() }), 8);
        if let Check::Bounds(i, n) = check {
            let f = self.cx.it().lang_items().PanicBoundsCheck.ok_or("panic_bounds_check not found")?;
            let args = vec![slot(i), slot(n)];
            self.call_fn(f, args, next, unwind, at);
            return Ok(());
        }
        let name = match check {
            Check::Overflow(b) => match b {
                Bin::Add => "add_overflow",
                Bin::Sub => "sub_overflow",
                Bin::Mul => "mul_overflow",
                Bin::Div => "div_overflow",
                Bin::Rem => "rem_overflow",
                Bin::Shl => "shl_overflow",
                _ => "shr_overflow",
            },
            Check::NegOverflow => "neg_overflow",
            Check::DivZero => "div_by_zero",
            Check::RemZero => "rem_by_zero",
            Check::Resumed => "async_fn_resumed",
            Check::ResumedPanic => "async_fn_resumed_panic",
            Check::Bounds(..) => unreachable!(),
        };
        let name = format!("panic_const_{name}");
        let f = crate::find::function(self.cx.db, LangCrateOrigin::Core, &["panicking", "panic_const", &name])
            .ok_or_else(|| format!("{name} not found"))?;
        self.call_fn(f, vec![], next, unwind, at);
        Ok(())
    }
    fn inst(&self, i: &Inst<'db>) -> Inst<'db> {
        match *i {
            Inst::Closure(c, a) => Inst::Closure(c, self.cx.subst(a, self.ga)),
            i => i,
        }
    }
}

pub fn field_off<'db>(cx: &Cx<'db>, t: Ty<'db>, v: Option<u32>, i: u32) -> Res<usize> {
    let l = cx.layout(t)?;
    Ok(match (&l.variants, v) {
        (Variants::Multiple { variants, .. }, Some(v)) => variants[RustcEnumVariantIdx(v as usize)]
            .field_offsets
            .iter()
            .nth(i as usize)
            .ok_or("field outside the layout")?
            .bytes_usize(),
        _ => {
            if (i as usize) < l.fields.count() {
                l.fields.offset(i as usize).bytes_usize()
            } else {
                0
            }
        }
    })
}

impl std::fmt::Debug for Op<'_> {
    fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let u = |u: &u32| if *u == NONE { String::new() } else { format!(" unwind {u}") };
        match self {
            Op::Copy { d, s, n } => write!(o, "{d:?} = {s:?} ({n})"),
            Op::Addr { d, p, .. } => write!(o, "{d:?} = &{p:?}"),
            Op::Bin { op, d, a, b, t, .. } => write!(o, "{d:?} = {op:?}{} {a:?}, {b:?}", t.size),
            Op::Checked { op, d, f, a, b, .. } => write!(o, "{d:?}, {f:?} = {op:?}? {a:?}, {b:?}"),
            Op::BytesEq { d, a, b, .. } => write!(o, "{d:?} = bytes {a:?} == {b:?}"),
            Op::Yield => write!(o, "yield"),
            Op::Load { d, p, n } => write!(o, "{d:?} = atomic *{p:?} ({n})"),
            Op::Store { p, s, n } => write!(o, "atomic *{p:?} = {s:?} ({n})"),
            Op::Un { op, d, a, .. } => write!(o, "{d:?} = {op:?} {a:?}"),
            Op::Conv { d, a, from, to } => write!(o, "{d:?} = {a:?} {from:?} -> {to:?}"),
            Op::Fatten { d, s, meta } => write!(o, "{d:?} = {s:?}, {meta}"),
            Op::Repeat { d, s, n, count } => write!(o, "{d:?} = [{s:?} ({n}); {count}]"),
            Op::SetTag { d, variant, .. } => write!(o, "variant {d:?} = {variant}"),
            Op::Variant { d, p, .. } => write!(o, "{d:?} = variant {p:?}"),
            Op::Len { d, p, fixed } => write!(o, "{d:?} = len {p:?} {fixed:?}"),
            Op::Jump(t) => write!(o, "jump {t}"),
            Op::Loop(t) => write!(o, "loop {t}"),
            Op::Fast { f, k } => write!(o, "fast {f:p} {k:?}"),
            Op::FastBr { k, yes, no, .. } => write!(o, "fast {k:?} ? {yes} : {no}"),
            Op::FastOv { k, fail, .. } => write!(o, "fast {k:?} else {fail}"),
            Op::FastAssert { k, expected, fail, .. } => write!(o, "check {k:?} == {expected} else {fail}"),
            Op::Switch { a, cases, other, .. } => write!(o, "switch {a:?} {cases:?} else {other}"),
            Op::Assert { a, expected, fail } => write!(o, "check {a:?} == {expected} else {fail}"),
            Op::Call { e, args, d, next, unwind, .. } => {
                write!(o, "{d:?} = call {} {args:?} -> {next}{}", e.code.get().map_or("?", |c| &c.name), u(unwind))
            }
            Op::CallPtr { f, args, d, next, unwind, .. } => {
                write!(o, "{d:?} = call *{f:?} {args:?} -> {next}{}", u(unwind))
            }
            Op::CallDyn(y) => write!(o, "{:?} = virtual call {:?} -> {}{}", y.d, y.args, y.next, u(&y.unwind)),
            Op::DropAt { p, next, unwind, .. } => write!(o, "drop {p:?} -> {next}{}", u(unwind)),
            Op::Native { args, d, .. } => write!(o, "{d:?} = native {args:?}"),
            Op::Catch { next, .. } => write!(o, "catch -> {next}"),
            Op::Raise { a, unwind } => write!(o, "panic {a:?}{}", u(unwind)),
            Op::Return => write!(o, "return"),
            Op::Resume => write!(o, "resume"),
            Op::Unreachable => write!(o, "unreachable"),
            Op::Tick(b) => write!(o, "turn {b}"),
            Op::Jit { entry, .. } => write!(o, "machine {entry}"),
            Op::Failed => write!(o, "failure"),
            Op::Trap(m) => write!(o, "error {m}"),
        }
    }
}
impl std::fmt::Debug for Lp {
    fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(o, "@{}", self.base)?;
        for s in self.steps.iter() {
            write!(o, ".{s:?}")?;
        }
        Ok(())
    }
}
impl std::fmt::Debug for Val {
    fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Val::P(p) => write!(o, "{p:?}"),
            Val::C(c) => write!(o, "#{:#x}", c.get()),
            Val::M(p) => write!(o, "*{p:p}"),
        }
    }
}
