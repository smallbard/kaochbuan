//! The IL: typed registers, basic blocks, explicit drops and unwind paths.
use std::fmt;

use hir_def::{ConstId, FunctionId, StaticId, VariantId};
use hir_def::hir::ExprId;
use hir_ty::{InferBodyId, db::{InternedClosureId, InternedCoroutineId}, next_solver::{self as ns, GenericArgs, Ty}};

/// Register. `0` is the return value, then come the parameters.
pub type Local = u32;
pub type Block = u32;
pub const RET: Local = 0;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Proj {
    Deref,
    /// Variant (enums only) then field, in declaration order.
    Field(Option<u32>, u32),
    Index(Local),
    ConstIndex { offset: u64, from_end: bool },
    Subslice { from: u64, to: u64 },
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Place { pub local: Local, pub proj: Vec<Proj> }

impl Place {
    pub fn then(&self, p: Proj) -> Place { let mut r = self.clone(); r.proj.push(p); r }
}
impl From<Local> for Place { fn from(local: Local) -> Place { Place { local, proj: vec![] } } }

#[derive(Clone, PartialEq)]
pub enum Const<'db> {
    /// Integer, boolean, character or float, by its bits.
    Bits(u128),
    /// `&'static str` or `&'static [u8]` / `&'static [u8; N]`, depending on the type.
    Str(Box<[u8]>),
    /// Value without size: function, constructor, unit struct.
    Zst,
    Item(ConstId, GenericArgs<'db>),
    /// Address of a static.
    Static(StaticId),
    Param(ns::Const<'db>),
    /// `offset_of!(type, fields)`.
    Offset(ns::Ty<'db>, Box<[String]>),
    /// Expression evaluated only once: `const { … }`.
    Inline(InferBodyId<'db>, ExprId),
    /// Address of an expression promoted to a static: `&5`.
    Promoted(InferBodyId<'db>, ExprId),
}

#[derive(Clone, PartialEq)]
pub enum Operand<'db> { Copy(Place), Move(Place), Const(Const<'db>, Ty<'db>) }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bin { Add, Sub, Mul, Div, Rem, And, Or, Xor, Shl, Shr, Eq, Ne, Lt, Le, Gt, Ge }
impl Bin { pub fn is_cmp(self) -> bool { matches!(self, Bin::Eq | Bin::Ne | Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge) } }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Un { Not, Neg }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cast {
    /// `as` between scalars and pointers.
    As,
    Unsize,
    /// Function or closure to function pointer.
    FnPtr,
    /// Same bits.
    Bits,
}

#[derive(Clone, PartialEq)]
pub enum Rvalue<'db> {
    Use(Operand<'db>),
    /// Address of a place, with its metadata.
    Addr(Place),
    /// Modular arithmetic, or comparison.
    Bin(Bin, Operand<'db>, Operand<'db>),
    /// `(result, overflow)`.
    Checked(Bin, Operand<'db>, Operand<'db>),
    /// Equality of the content of two `&str` or `&[u8]`.
    BytesEq(Operand<'db>, Operand<'db>),
    Un(Un, Operand<'db>),
    Cast(Cast, Operand<'db>),
    /// Tuple, array, closure or future if the variant is absent.
    Aggregate(Option<VariantId>, Vec<Operand<'db>>),
    Union(u32, Operand<'db>),
    Repeat(Operand<'db>),
    /// Variant number, for matching.
    Variant(Place),
    /// Discriminant, for `as`.
    Discr(Place),
    Len(Place),
}

#[derive(Clone, PartialEq)]
pub struct Stmt<'db> { pub dest: Place, pub rv: Rvalue<'db> }

#[derive(Clone, PartialEq)]
pub enum Callee<'db> {
    Fn(FunctionId, GenericArgs<'db>),
    Ptr(Operand<'db>),
    Inst(Inst<'db>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Check { Overflow(Bin), NegOverflow, /// Index and length.
    Bounds(Local, Local), DivZero, RemZero,
    /// Future already finished, or interrupted by a panic.
    Resumed, ResumedPanic }

/// Expression at the origin of a call, to give its location.
pub type At = Option<ExprId>;

#[derive(Clone, PartialEq)]
pub enum Term<'db> {
    Goto(Block),
    Switch { op: Operand<'db>, cases: Vec<(u128, Block)>, other: Block },
    Assert { cond: Operand<'db>, expected: bool, check: Check, target: Block, unwind: Option<Block>, at: At },
    Drop { place: Place, target: Block, unwind: Option<Block> },
    Call { func: Callee<'db>, args: Vec<Operand<'db>>, dest: Place, target: Block, unwind: Option<Block>, at: At },
    /// Starts unwinding with this payload (`Box<dyn Any + Send>`).
    Raise(Operand<'db>),
    /// Suspends an `async` body: what follows is the resumption, or the drop. Absent after `coroutine::split`.
    Yield { target: Block, drop: Block },
    Return,
    /// Continues unwinding in the caller.
    Resume,
    Unreachable,
}

#[derive(Clone, PartialEq)]
pub struct Bb<'db> { pub stmts: Vec<Stmt<'db>>, pub term: Term<'db> }

impl<'db> Operand<'db> { fn constant(&self) -> Option<&Const<'db>> { match self { Operand::Const(c, _) => Some(c), _ => None } } }
impl<'db> Bb<'db> {
    /// All the constants of the block.
    pub fn constants(&self, f: &mut dyn FnMut(&Const<'db>)) {
        let mut op = |o: &Operand<'db>| if let Some(c) = o.constant() { f(c) };
        for s in &self.stmts {
            match &s.rv {
                Rvalue::Use(a) | Rvalue::Un(_, a) | Rvalue::Cast(_, a) | Rvalue::Union(_, a) | Rvalue::Repeat(a) => op(a),
                Rvalue::Bin(_, a, b) | Rvalue::Checked(_, a, b) | Rvalue::BytesEq(a, b) => { op(a); op(b); }
                Rvalue::Aggregate(_, v) => v.iter().for_each(&mut op),
                Rvalue::Addr(_) | Rvalue::Variant(_) | Rvalue::Discr(_) | Rvalue::Len(_) => {}
            }
        }
        match &self.term {
            Term::Switch { op: a, .. } | Term::Assert { cond: a, .. } | Term::Raise(a) => op(a),
            Term::Call { func, args, .. } => { if let Callee::Ptr(a) = func { op(a); } args.iter().for_each(op); }
            _ => {}
        }
    }
}

#[derive(Clone, PartialEq)]
pub struct Body<'db> {
    pub locals: Vec<Ty<'db>>,
    /// Number of parameters: registers `1..=args`.
    pub args: usize,
    pub blocks: Vec<Bb<'db>>,
    /// Types that rust-analyzer considers different (expected, found) while they can be equal once
    /// concrete, for instance with specialized associated types. Checked at instantiation.
    pub same: Vec<(Ty<'db>, Ty<'db>)>,
    /// Contains temporaries that live as long as the program.
    pub keep: bool,
}

/// What can be called: an instantiated function, or code made by the VM.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Inst<'db> {
    Fn(FunctionId, GenericArgs<'db>),
    Closure(InternedClosureId<'db>, GenericArgs<'db>),
    /// `Future::poll` of an `async` body; `true`: see `lower::Root::Coroutine`.
    Poll(InternedCoroutineId<'db>, bool, GenericArgs<'db>),
    Const(ConstId, GenericArgs<'db>),
    Static(StaticId),
    /// Expression evaluated once; `true`: without its adjustments (promotion).
    Inline(InferBodyId<'db>, ExprId, bool, GenericArgs<'db>),
    /// `drop_in_place::<T>`.
    Drop(Ty<'db>),
    /// Constructor used as a function.
    Ctor(VariantId, Ty<'db>),
    /// `Fn*::call*` on a closure, a function or a pointer; `true`: `self` by value.
    CallShim { self_ty: Ty<'db>, args: Ty<'db>, ret: Ty<'db>, by_value: bool },
    /// Closure without captures seen as a function pointer.
    ClosurePtr(Ty<'db>),
    /// Body of a derived method (`derive`) or one provided by the compiler.
    Derive(Derived, FunctionId, Ty<'db>, GenericArgs<'db>),
    /// `__rust_start_panic`: takes the payload and starts unwinding.
    StartPanic,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Derived { Clone, Default, Debug, Hash, Cmp, PartialCmp, Eq }

impl fmt::Debug for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "_{}", self.local)?;
        for p in &self.proj {
            match p {
                Proj::Deref => write!(f, ".*")?,
                Proj::Field(None, i) => write!(f, ".{i}")?,
                Proj::Field(Some(v), i) => write!(f, ".v{v}.{i}")?,
                Proj::Index(l) => write!(f, "[_{l}]")?,
                Proj::ConstIndex { offset, from_end } => write!(f, "[{}{offset}]", if *from_end { "-" } else { "" })?,
                Proj::Subslice { from, to } => write!(f, "[{from}..-{to}]")?,
            }
        }
        Ok(())
    }
}
impl fmt::Debug for Operand<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Operand::Copy(p) => write!(f, "{p:?}"),
            Operand::Move(p) => write!(f, "move {p:?}"),
            Operand::Const(c, _) => match c {
                Const::Bits(b) => write!(f, "{b}"),
                Const::Str(s) => write!(f, "{:?}", String::from_utf8_lossy(s)),
                Const::Zst => write!(f, "()"),
                Const::Item(..) => write!(f, "const"),
                Const::Static(_) => write!(f, "&static"),
                Const::Param(_) => write!(f, "param"),
                Const::Offset(t, n) => write!(f, "offset_of({t:?}, {n:?})"),
                Const::Inline(..) => write!(f, "const{{}}"),
                Const::Promoted(..) => write!(f, "&promoted"),
            },
        }
    }
}
impl fmt::Debug for Rvalue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Rvalue::Use(o) => write!(f, "{o:?}"),
            Rvalue::Addr(p) => write!(f, "&{p:?}"),
            Rvalue::Bin(b, x, y) => write!(f, "{b:?} {x:?}, {y:?}"),
            Rvalue::Checked(b, x, y) => write!(f, "{b:?}? {x:?}, {y:?}"),
            Rvalue::BytesEq(x, y) => write!(f, "BytesEq {x:?}, {y:?}"),
            Rvalue::Un(u, x) => write!(f, "{u:?} {x:?}"),
            Rvalue::Cast(c, x) => write!(f, "cast.{c:?} {x:?}"),
            Rvalue::Aggregate(_, o) => write!(f, "agg {o:?}"),
            Rvalue::Union(i, o) => write!(f, "union.{i} {o:?}"),
            Rvalue::Repeat(o) => write!(f, "[{o:?}; _]"),
            Rvalue::Variant(p) => write!(f, "variant {p:?}"),
            Rvalue::Discr(p) => write!(f, "discr {p:?}"),
            Rvalue::Len(p) => write!(f, "len {p:?}"),
        }
    }
}
impl fmt::Debug for Term<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Goto(b) => write!(f, "goto b{b}"),
            Term::Switch { op, cases, other } => write!(f, "switch {op:?} {cases:?} else b{other}"),
            Term::Assert { cond, expected, check, target, unwind, .. } => write!(f, "assert {cond:?} == {expected} ({check:?}) -> b{target}, unwind {unwind:?}"),
            Term::Drop { place, target, unwind } => write!(f, "drop {place:?} -> b{target}, unwind {unwind:?}"),
            Term::Raise(o) => write!(f, "panic {o:?}"),
            Term::Call { args, dest, target, unwind, func, .. } => {
                let n = match func { Callee::Fn(id, _) => format!("{id:?}"), Callee::Ptr(o) => format!("*{o:?}"), Callee::Inst(_) => "shim".into() };
                write!(f, "{dest:?} = call {n}{args:?} -> b{target}, unwind {unwind:?}")
            }
            Term::Yield { target, drop } => write!(f, "yield -> b{target}, dropped b{drop}"),
            Term::Return => write!(f, "return"),
            Term::Resume => write!(f, "resume"),
            Term::Unreachable => write!(f, "unreachable"),
        }
    }
}
impl fmt::Debug for Body<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, t) in self.locals.iter().enumerate() { writeln!(f, "  _{i}: {t:?}")?; }
        for (i, b) in self.blocks.iter().enumerate() {
            writeln!(f, "b{i}:")?;
            for s in &b.stmts { writeln!(f, "  {:?} = {:?}", s.dest, s.rv)?; }
            writeln!(f, "  {:?}", b.term)?;
        }
        Ok(())
    }
}
