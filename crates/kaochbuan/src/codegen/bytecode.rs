//! The code that the machine runs: operations on resolved places, functions, and slots of the function table.
//!
//! Only definitions: `generate` produces this code from the IL, `opt` and `fast` speed it up, `jit` compiles it.
use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
    rc::Rc,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Acquire},
    },
};

use hir_def::FunctionId;
use hir_ty::next_solver::{GenericArgs, Ty};

pub use crate::codegen::steps::Steps;
use crate::{
    Res,
    codegen::{
        abi::Sig,
        shared::{Count, Shared},
        values::{Num, Tag},
    },
    il::{Bin, Inst, Un},
};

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
        f: FastFn,
        k: K,
    },
    FastBr {
        f: FastTest,
        k: K,
        yes: u32,
        no: u32,
    },
    /// Computation that panics if it overflows.
    FastOv {
        f: FastTest,
        k: K,
        fail: u32,
    },
    FastAssert {
        f: FastTest,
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
        sig: Rc<Res<Sig>>,
        /// Last target of the machine, whose shape the machine code follows.
        seen: Rc<Shared<Option<&'db Entry<'db>>>>,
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
        direct: Option<Direct>,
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
    pub seen: Rc<Seen<'db>>,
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
    /// The form from which this one was made: frames may still run it.
    pub origin: Shared<Option<&'db Code<'db>>>,
    /// Optimized form before instruction selection, to inline it elsewhere. Absent: base code.
    pub opt: Option<Box<Ir<'db>>>,
    /// Where to resume a loop of the base code.
    pub osr: Vec<(u32, u32)>,
    /// Where to resume a loop of the optimized code, in the machine code.
    pub heads: Vec<(u32, u32)>,
    /// This code, for its own machine code, which gives this address when it hands over to the interpreter.
    pub home: Option<&'static Shared<usize>>,
    /// Machine code that other compiled functions can call directly, or 0.
    pub addr: Shared<usize>,
    pub jit: RefCell<Jit<'db>>,
    /// Nothing more to expect from the compilation: the result is in `machine`, or there will never be one.
    pub settled: Shared<bool>,
    pub machine: Shared<Option<&'db Code<'db>>>,
    /// Better form, whose machine code is being prepared, and the number of reloads when it was made.
    pub next: Cell<Option<(&'db Code<'db>, u64)>>,
    /// Inlined functions: this code is outdated if one of them changes.
    pub inlined: Vec<&'db Entry<'db>>,
}

/// Progress of the compilation to machine code.
#[derive(Default)]
pub enum Jit<'db> {
    #[default]
    No,
    Pending(Box<Pending<'db>>),
}

impl<'db> Code<'db> {
    /// Withdraws this code and the forms from which it was made: a frame that still runs one of them must neither
    /// publish it again nor enter the version that replaces it.
    pub fn retire(&self) {
        self.stale.set(true);
        let mut from = self.origin.get();
        while let Some(c) = from {
            c.stale.set(true);
            from = c.origin.get();
        }
    }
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

/// Returned by the machine code when it did nothing: the interpreter must make this call.
pub const REFUSED: u32 = u32::MAX - 1;
/// Takes the place of the machine code of a function that has none.
pub extern "C" fn refuse() -> u32 {
    REFUSED
}

/// Slot of the function table: the caller keeps the address, the code behind it can change.
pub struct Entry<'db> {
    pub inst: Inst<'db>,
    code: Shared<Option<&'db Code<'db>>>,
    /// Where the machine code calls this function: its own machine code, or `refuse`, but always something.
    pub door: Shared<usize>,
    /// Place of the arguments and the result, assumed fixed by the machine code of its callers.
    pub shape: Cell<Option<u64>>,
    /// The same, read by the machine code; 0 if unknown.
    pub digest: Cell<u64>,
    /// Type of the result, if it contains a future: the callers then depend on the body of that future.
    pub gives: Cell<Option<Ty<'db>>>,
    /// A function that it calls became hot since it was optimized: optimizing it again is worth it.
    pub again: Shared<bool>,
    /// How many times it was optimized again.
    pub rounds: Cell<u8>,
}
impl<'db> Entry<'db> {
    pub fn new(inst: Inst<'db>) -> Self {
        Entry {
            inst,
            code: Default::default(),
            door: Shared::new(refuse as *const () as usize),
            shape: Cell::new(None),
            digest: Cell::new(0),
            gives: Cell::new(None),
            again: Shared::new(false),
            rounds: Cell::new(0),
        }
    }
    #[inline(always)]
    pub fn code(&self) -> Option<&'db Code<'db>> {
        self.code.get()
    }
    /// Publishes this code, for the interpreter and for the machine code.
    pub fn publish(&self, c: &'db Code<'db>) {
        // A new body starts over.
        if c.opt.is_none() {
            self.again.set(false);
            self.rounds.set(0);
        }
        self.code.set(Some(c));
        let at = c.addr.get();
        self.door.set(if at == 0 { refuse as *const () as usize } else { at });
    }
    /// The next call will translate the function again.
    pub fn withdraw(&self) -> Option<&'db Code<'db>> {
        self.door.set(refuse as *const () as usize);
        self.code.replace(None)
    }
    /// Records the shape of `c`.
    pub fn fix(&self, c: &Code<'_>) {
        self.shape.set(Some(c.shape()));
        self.digest.set(c.shape());
    }
}

/// Operands: positions in the frame, offset, indexing step and constant.
#[derive(Clone, Copy, Default, Debug)]
pub struct K {
    pub d: u32,
    pub a: u32,
    pub b: u32,
    pub o: u32,
    pub s: u32,
    pub x: u32,
    pub c: u64,
}
pub type FastFn = unsafe fn(*mut u8, &K);
/// Returns the condition, or the overflow.
pub type FastTest = unsafe fn(*mut u8, &K) -> bool;

/// Receives the address of each argument and that of the result.
pub type NativeFn = Rc<dyn Fn(&[*mut u8], *mut u8) -> Res<()>>;
/// What the machine code does itself, without going through the closure. None of this fails.
#[derive(Clone, Copy)]
pub enum Direct {
    Nop,
    /// Address of a function whose arguments each fit in an 8-byte register, and whether it returns a value.
    Call(usize, bool),
    /// Copy of elements of this size, which may overlap.
    Copy(usize),
    /// Choice between two values of this size: 1, 2, 4, 8 or 16.
    Select(usize),
    /// Operation on vectors of 16 bytes.
    Simd(Simd, Num),
    /// Computation on integers of this type, without any other effect.
    Int(Int, Num),
    /// Number of elements of this size between two pointers.
    Distance(usize),
    /// Order of two areas of memory, as an `i32`.
    Order,
    /// Equality of two areas of this size.
    Equal(usize),
    /// The same byte in all the elements of this size.
    Fill(usize),
}
/// Operations on integers that the processor has too.
#[derive(Clone, Copy, Debug)]
pub enum Int {
    Ones,
    LeadingZeros,
    TrailingZeros,
    SwapBytes,
    ReverseBits,
    RotateLeft,
    RotateRight,
    /// Addition or subtraction that stops at the bounds of the type.
    Saturating(Bin),
    /// -1, 0 or 1.
    Order,
    And,
}
/// Operations on vectors that the processor has too. The number that goes with them describes the lanes.
#[derive(Clone, Copy, Debug)]
pub enum Simd {
    Splat,
    Bin(Bin),
    /// Addition or subtraction that stops at the bounds of the type.
    Saturating(Bin),
    Neg,
    /// The sign of each lane, as an integer.
    Bitmask,
    /// Lane by lane, according to a mask of lanes of the same size.
    Select,
    Shuffle,
    Extract,
    Insert,
    /// Is one lane, or each lane, not zero?
    Any,
    All,
    /// The same bits, under another type.
    Same,
}

/// A function being optimized, as blocks (see `opt`).
#[derive(Clone)]
pub struct Ir<'db> {
    /// The last element of a block is its jump; `Assert` can exit before.
    pub blocks: Vec<Vec<Op<'db>>>,
    /// Registers: position and size, sorted.
    pub locals: Vec<(u32, u32)>,
    pub frame: usize,
    /// Loop heads of the original code, where one can enter: (original instruction, block).
    pub roots: Vec<(u32, u32)>,
    pub inlined: Vec<&'db Entry<'db>>,
    pub weight: usize,
}

/// Address of the code once ready; 0 while pending, 1 if the compilation failed.
pub type Slot = Arc<AtomicUsize>;
pub const FAILED: usize = 1;
/// A compilation in progress.
pub struct Pending<'db> {
    pub slot: Slot,
    pub code: RefCell<Option<Code<'db>>>,
}
impl<'db> Pending<'db> {
    /// The compiler has answered, with or without a result.
    pub fn finished(&self) -> bool {
        self.slot.load(Acquire) != 0
    }
    /// The compiled code, once and only once.
    pub fn take(&self, wait: bool) -> Option<Code<'db>> {
        let mut at = self.slot.load(Acquire);
        while wait && at == 0 {
            std::thread::yield_now();
            at = self.slot.load(Acquire);
        }
        if at == 0 {
            return None;
        }
        let mut c = self.code.borrow_mut().take()?;
        if at == FAILED {
            return None;
        }
        for op in &mut c.ops {
            if let Op::Jit { f, .. } = op {
                *f = at;
            }
        }
        Some(c)
    }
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
pub type Old<'db> = Rc<HashMap<Inst<'db>, &'db Entry<'db>>>;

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
                write!(o, "{d:?} = call {} {args:?} -> {next}{}", e.code().map_or("?", |c| &c.name), u(unwind))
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
