//! L'IL : registres typés, blocs de base, destructions et chemins de déroulement explicites.
use std::fmt;

use hir_def::{ConstId, FunctionId, StaticId, VariantId};
use hir_def::hir::ExprId;
use hir_ty::{InferBodyId, db::{InternedClosureId, InternedCoroutineId}, next_solver::{self as ns, GenericArgs, Ty}};

/// Registre. `0` est la valeur de retour, puis viennent les paramètres.
pub type Local = u32;
pub type Block = u32;
pub const RET: Local = 0;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Proj {
    Deref,
    /// Variante (énumérations seulement) puis champ, en ordre de déclaration.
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
    /// Entier, booléen, caractère ou flottant, par ses bits.
    Bits(u128),
    /// `&'static str` ou `&'static [u8]` / `&'static [u8; N]`, selon le type.
    Str(Box<[u8]>),
    /// Valeur sans taille : fonction, constructeur, structure unité.
    Zst,
    Item(ConstId, GenericArgs<'db>),
    /// Adresse d'une statique.
    Static(StaticId),
    Param(ns::Const<'db>),
    /// `offset_of!(type, champs)`.
    Offset(ns::Ty<'db>, Box<[String]>),
    /// Expression évaluée une seule fois : `const { … }`.
    Inline(InferBodyId<'db>, ExprId),
    /// Adresse d'une expression promue en statique : `&5`.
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
    /// `as` entre scalaires et pointeurs.
    As,
    Unsize,
    /// Fonction ou fermeture vers pointeur de fonction.
    FnPtr,
    /// Mêmes bits.
    Bits,
}

#[derive(Clone, PartialEq)]
pub enum Rvalue<'db> {
    Use(Operand<'db>),
    /// Adresse d'une place, avec ses métadonnées.
    Addr(Place),
    /// Arithmétique modulo, ou comparaison.
    Bin(Bin, Operand<'db>, Operand<'db>),
    /// `(résultat, débordement)`.
    Checked(Bin, Operand<'db>, Operand<'db>),
    /// Égalité du contenu de deux `&str` ou `&[u8]`.
    BytesEq(Operand<'db>, Operand<'db>),
    Un(Un, Operand<'db>),
    Cast(Cast, Operand<'db>),
    /// Tuple, tableau, fermeture ou futur si la variante est absente.
    Aggregate(Option<VariantId>, Vec<Operand<'db>>),
    Union(u32, Operand<'db>),
    Repeat(Operand<'db>),
    /// Numéro de variante, pour le filtrage.
    Variant(Place),
    /// Discriminant, pour `as`.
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
pub enum Check { Overflow(Bin), NegOverflow, /// Indice et longueur.
    Bounds(Local, Local), DivZero, RemZero,
    /// Futur déjà terminé, ou interrompu par un panic.
    Resumed, ResumedPanic }

/// Expression à l'origine d'un appel, pour en donner la position.
pub type At = Option<ExprId>;

#[derive(Clone, PartialEq)]
pub enum Term<'db> {
    Goto(Block),
    Switch { op: Operand<'db>, cases: Vec<(u128, Block)>, other: Block },
    Assert { cond: Operand<'db>, expected: bool, check: Check, target: Block, unwind: Option<Block>, at: At },
    Drop { place: Place, target: Block, unwind: Option<Block> },
    Call { func: Callee<'db>, args: Vec<Operand<'db>>, dest: Place, target: Block, unwind: Option<Block>, at: At },
    /// Lance le déroulement avec cette charge (`Box<dyn Any + Send>`).
    Raise(Operand<'db>),
    /// Suspend un corps `async` : la suite est la reprise, ou l'abandon. Absent après `coroutine::split`.
    Yield { target: Block, drop: Block },
    Return,
    /// Poursuit le déroulement chez l'appelant.
    Resume,
    Unreachable,
}

#[derive(Clone, PartialEq)]
pub struct Bb<'db> { pub stmts: Vec<Stmt<'db>>, pub term: Term<'db> }

impl<'db> Operand<'db> { fn constant(&self) -> Option<&Const<'db>> { match self { Operand::Const(c, _) => Some(c), _ => None } } }
impl<'db> Bb<'db> {
    /// Toutes les constantes du bloc.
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
    /// Nombre de paramètres : registres `1..=args`.
    pub args: usize,
    pub blocks: Vec<Bb<'db>>,
    /// Types que rust-analyzer juge différents (attendu, trouvé) alors qu'ils peuvent être égaux une fois
    /// concrets, par exemple avec des types associés spécialisés. Vérifiés à l'instanciation.
    pub same: Vec<(Ty<'db>, Ty<'db>)>,
    /// Contient des temporaires qui vivent autant que le programme.
    pub keep: bool,
}

/// Ce que l'on peut appeler : une fonction instanciée, ou du code fabriqué par la VM.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Inst<'db> {
    Fn(FunctionId, GenericArgs<'db>),
    Closure(InternedClosureId<'db>, GenericArgs<'db>),
    /// `Future::poll` d'un corps `async` ; `true` : voir `lower::Root::Coroutine`.
    Poll(InternedCoroutineId<'db>, bool, GenericArgs<'db>),
    Const(ConstId, GenericArgs<'db>),
    Static(StaticId),
    /// Expression évaluée une fois ; `true` : sans ses ajustements (promotion).
    Inline(InferBodyId<'db>, ExprId, bool, GenericArgs<'db>),
    /// `drop_in_place::<T>`.
    Drop(Ty<'db>),
    /// Constructeur utilisé comme fonction.
    Ctor(VariantId, Ty<'db>),
    /// `Fn*::call*` sur une fermeture, une fonction ou un pointeur ; `true` : `self` par valeur.
    CallShim { self_ty: Ty<'db>, args: Ty<'db>, ret: Ty<'db>, by_value: bool },
    /// Fermeture sans capture vue comme pointeur de fonction.
    ClosurePtr(Ty<'db>),
    /// Corps d'une méthode dérivée (`derive`) ou fournie par le compilateur.
    Derive(Derived, FunctionId, Ty<'db>, GenericArgs<'db>),
    /// `__rust_start_panic` : prend la charge et lance le déroulement.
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
                Const::Promoted(..) => write!(f, "&promu"),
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
            Term::Switch { op, cases, other } => write!(f, "switch {op:?} {cases:?} sinon b{other}"),
            Term::Assert { cond, expected, check, target, unwind, .. } => write!(f, "assert {cond:?} == {expected} ({check:?}) -> b{target}, déroule {unwind:?}"),
            Term::Drop { place, target, unwind } => write!(f, "drop {place:?} -> b{target}, déroule {unwind:?}"),
            Term::Raise(o) => write!(f, "panique {o:?}"),
            Term::Call { args, dest, target, unwind, func, .. } => {
                let n = match func { Callee::Fn(id, _) => format!("{id:?}"), Callee::Ptr(o) => format!("*{o:?}"), Callee::Inst(_) => "shim".into() };
                write!(f, "{dest:?} = call {n}{args:?} -> b{target}, déroule {unwind:?}")
            }
            Term::Yield { target, drop } => write!(f, "yield -> b{target}, abandon b{drop}"),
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
