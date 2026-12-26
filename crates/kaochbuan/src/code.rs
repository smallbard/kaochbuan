//! Instanciation : l'IL générique devient du code résolu (offsets, tailles, cibles d'appel).
use std::cell::{Cell, RefCell};

use either::Either;
use hir_def::{CallableDefId, DefWithBodyId, FunctionId, HasModule, ItemContainerId, Lookup, VariantId, signatures::{FunctionSignature, StaticFlags, StaticSignature}};
use hir_ty::{
    layout::{Layout, RustcEnumVariantIdx, TagEncoding, Variants},
    method_resolution::{is_dyn_method, lookup_impl_const},
    next_solver::{ConstKind, GenericArgs, Ty, TyKind},
};
use rustc_type_ir::{ClosureKind, inherent::{GenericArgs as _, IntoKind}};

use base_db::LangCrateOrigin;

use crate::{sync::Shared, fast::{self, K}, opt::Ir, Res, bail, coroutine::{STATE, UPVARS}, il::*, interp::Machine, intrinsics::{self, NativeFn}, ty::Cx};

pub const NONE: u32 = u32::MAX;

/// Accès mémoire : base dans le cadre, puis étapes.
#[derive(Clone, PartialEq)]
pub struct Lp { pub base: u32, pub steps: Box<[Step]> }
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Step {
    Off(usize), Deref, DerefFat,
    Index { local: u32, stride: usize },
    FromEnd { offset: usize, stride: usize },
    Sub { from: usize, cut: usize, stride: usize },
    /// Champ final `dyn` : aligné selon la vtable.
    DynOff(usize),
}
#[derive(Clone)]
pub enum Val { P(Lp), C(u128), M(*const u8) }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind { U, I, F, Fat }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Num { pub kind: Kind, pub size: u8 }

/// Lecture et écriture du discriminant.
#[derive(Debug, Clone)]
pub struct Tag { pub off: usize, pub size: u8, pub enc: Enc }
#[derive(Debug, Clone)]
pub enum Enc {
    /// Valeur du discriminant de chaque variante.
    Direct(Box<[u128]>),
    Niche { untagged: u32, first: u32, last: u32, start: u128 },
    Single(u32),
}

#[derive(Clone)]
pub enum Op<'db> {
    Copy { d: Lp, s: Val, n: usize },
    Addr { d: Lp, p: Lp, fat: bool },
    Bin { op: Bin, t: Num, u: Num, d: Lp, a: Val, b: Val },
    Checked { op: Bin, t: Num, u: Num, /// Reçoit le débordement.
        f: Lp, d: Lp, a: Val, b: Val },
    BytesEq { d: Lp, a: Val, b: Val, len: Option<usize> },
    Un { op: Un, t: Num, d: Lp, a: Val },
    Conv { from: Num, to: Num, d: Lp, a: Val },
    /// Complète un pointeur fin par ses métadonnées.
    Fatten { d: Lp, s: Val, meta: usize },
    Repeat { d: Lp, s: Val, n: usize, count: usize },
    SetTag { d: Lp, tag: Box<Tag>, variant: u32 },
    Variant { d: Lp, p: Lp, tag: Box<Tag>, discr: Option<Box<[u128]>>, size: u8 },
    Len { d: Lp, p: Lp, fixed: Option<usize> },
    Jump(u32),
    /// Retour en tête de boucle : compté, pour repérer les boucles chaudes.
    Loop(u32),
    /// Tête de boucle du code optimisé (numéro de bloc) : compte les tours et laisse passer les autres threads.
    Tick(u32),
    /// Code machine, par l'une de ses entrées ; il rend le numéro de l'instruction à exécuter ensuite.
    Jit { f: usize, entry: u32 },
    /// Lecture et écriture atomiques de `n` octets à l'adresse `p`, dans l'ordre le plus
    /// strict : rust-analyzer ne dit pas lequel le programme demande.
    Load { d: Lp, p: Val, n: u8 },
    Store { p: Val, s: Val, n: u8 },
    /// Une fonction native appelée par le code machine a échoué.
    Failed,
    /// Point de passage du code machine : laisse faire un rechargement.
    Yield,
    /// Opérations spécialisées par l'optimiseur.
    Fast { f: fast::F, k: K },
    FastBr { f: fast::C, k: K, yes: u32, no: u32 },
    /// Calcul qui panique s'il déborde.
    FastOv { f: fast::C, k: K, fail: u32 },
    FastAssert { f: fast::C, k: K, expected: bool, fail: u32 },
    Switch { a: Val, t: Num, cases: Box<[(u128, u32)]>, other: u32 },
    /// Continue, ou saute vers le bloc qui panique.
    Assert { a: Val, expected: bool, fail: u32 },
    Call { e: &'db Entry<'db>, args: Box<[Val]>, sizes: Box<[u32]>, d: Lp, ret: usize, next: u32, unwind: u32 },
    CallPtr { f: Val, args: Box<[Val]>, sizes: Box<[u32]>, d: Lp, ret: usize, next: u32, unwind: u32, /// Pour une cible native.
        sig: std::rc::Rc<Res<crate::ffi::Sig>>, /// Dernière cible de la machine, dont le code machine suit la forme.
        seen: std::rc::Rc<Shared<Option<&'db Entry<'db>>>> },
    CallDyn(Box<Dyn<'db>>),
    DropAt { e: Option<&'db Entry<'db>>, p: Lp, next: u32, unwind: u32 },
    Native { f: NativeFn, args: Box<[Val]>, sizes: Box<[u32]>, d: Lp, ret: usize, /// Pour le code machine, qui évite alors `f`.
        direct: Option<intrinsics::Direct> },
    Catch { args: Box<[Val]>, d: Lp, next: u32 },
    Raise { a: Val, unwind: u32 },
    Return, Resume, Unreachable,
    /// Code non traduit : l'erreur n'apparaît que si on l'atteint.
    Trap(String),
}
#[derive(Clone)]
pub struct Dyn<'db> {
    pub f: FunctionId, pub ga: GenericArgs<'db>, pub args: Box<[Val]>, pub sizes: Box<[u32]>, pub ret: usize, pub by_value: bool, pub d: Lp, pub next: u32, pub unwind: u32,
    /// Cibles déjà vues à ce site d'appel, par vtable.
    pub seen: std::rc::Rc<Seen<'db>>,
}

/// Liste de cibles virtuelles qui ne fait que s'allonger : lue sans verrou, allongée sous le verrou de traduction.
#[derive(Default)]
pub struct Seen<'db>(Shared<Option<&'db Target<'db>>>);
pub struct Target<'db> { vtable: usize, entry: &'db Entry<'db>, next: Seen<'db> }
impl<'db> Seen<'db> {
    pub fn iter(&self) -> impl Iterator<Item = (usize, &'db Entry<'db>)> { std::iter::successors(self.0.get(), |t| t.next.0.get()).map(|t| (t.vtable, t.entry)) }
    #[inline(always)]
    pub fn find(&self, vtable: usize) -> Option<&'db Entry<'db>> { self.iter().find(|t| t.0 == vtable).map(|t| t.1) }
    pub fn push(&self, vtable: usize, entry: &'db Entry<'db>) {
        let mut at = &self.0;
        while let Some(t) = at.get() { if t.vtable == vtable { return; } at = &t.next.0; }
        at.set(Some(Box::leak(Box::new(Target { vtable, entry, next: Default::default() }))));
    }
    /// Seulement quand tous les threads sont arrêtés.
    pub fn clear(&self) { self.0.set(None); }
}

pub struct Code<'db> { /// Le cadre doit survivre à l'appel.
    pub keep: bool,
    pub ops: Vec<Op<'db>>, pub frame: usize, pub align: usize, pub args: Vec<(u32, usize)>, pub ret: usize, pub name: String,
    /// Début de chaque bloc et registres (position, taille), pour l'optimiseur.
    pub starts: Vec<u32>, pub locals: Vec<(u32, u32)>,
    /// Appels et tours de boucle depuis la traduction.
    pub hits: Shared<u32>,
    /// Remplacé par un rechargement : les cadres actifs finissent dessus, sans l'optimiser.
    pub stale: Shared<bool>,
    pub entry: Shared<Option<&'db Entry<'db>>>,
    /// Forme optimisée avant choix des instructions, pour l'intégrer ailleurs. Absente : code de base.
    pub opt: Option<Box<Ir<'db>>>,
    /// Où reprendre une boucle du code de base.
    pub osr: Vec<(u32, u32)>,
    /// Où reprendre une boucle du code optimisé, dans le code machine.
    pub heads: Vec<(u32, u32)>,
    /// Code machine que d'autres fonctions compilées peuvent appeler directement, ou 0.
    pub addr: Shared<usize>,
    pub jit: RefCell<Jit<'db>>,
    /// Fonctions intégrées : ce code est périmé si l'une d'elles change.
    pub inlined: Vec<&'db Entry<'db>>,
}

/// Avancement de la compilation en code machine.
#[derive(Default)]
pub enum Jit<'db> { #[default] No, Pending(Box<crate::jit::Pending<'db>>), /// Fait, ou abandonné.
    Done }

impl Code<'_> {
    /// Résumé de la place des arguments et du résultat dans le cadre.
    pub fn shape(&self) -> u64 { shape(&self.args, self.ret) }
    /// Code d'une fonction qui ne se traduit pas : l'erreur, si on l'appelle.
    pub fn trap(name: String, m: String) -> Self {
        Code { keep: false, ops: vec![Op::Trap(m), Op::Unreachable], frame: 16, align: 16, args: vec![], ret: 0, name, starts: vec![0, 1], locals: vec![], hits: Shared::new(0), stale: Shared::new(true), addr: Default::default(), heads: vec![], jit: Default::default(), entry: Shared::new(None), opt: None, osr: vec![], inlined: vec![] }
    }
    /// Oublie les méthodes trouvées par table virtuelle.
    pub fn forget_targets(&self) { for op in &self.ops { if let Op::CallDyn(d) = op { d.seen.clear(); } } }
}

pub fn shape(args: &[(u32, usize)], ret: usize) -> u64 { use std::hash::{Hash, Hasher}; let mut h = std::hash::DefaultHasher::new(); (args, ret).hash(&mut h); h.finish() }

/// Case de la table des fonctions : l'appelant garde l'adresse, le code derrière peut changer.
pub struct Entry<'db> {
    pub inst: Inst<'db>, pub code: Shared<Option<&'db Code<'db>>>,
    /// Place des arguments et du résultat, supposée fixe par le code machine de ses appelants.
    pub shape: Cell<Option<u64>>,
    /// La même, lue par le code machine ; 0 si inconnue.
    pub digest: Cell<u64>,
    /// Type du résultat, s'il contient un futur : les appelants dépendent alors du corps de ce futur.
    pub gives: Cell<Option<Ty<'db>>>,
}
impl<'db> Entry<'db> {
    pub fn new(inst: Inst<'db>) -> Self { Entry { inst, code: Default::default(), shape: Cell::new(None), digest: Cell::new(0), gives: Cell::new(None) } }
    /// Retient la forme de `c`.
    pub fn fix(&self, c: &Code<'_>) { self.shape.set(Some(c.shape())); self.digest.set(c.shape()); }
}

pub enum To<'db> { Inst(Inst<'db>), Dyn, Native(FunctionId, GenericArgs<'db>), Panic(&'static str) }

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
                    untagged: untagged_variant.0 as u32, first: niche_variants.start.0 as u32, last: niche_variants.last.0 as u32, start: *niche_start,
                },
            };
            Tag { off, size, enc }
        }
    })
}
pub fn discriminants<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Vec<u128>> {
    let TyKind::Adt(a, _) = t.kind() else { return Ok(vec![0]) };
    let hir_def::AdtId::EnumId(e) = a.def_id() else { return Ok(vec![0]) };
    e.enum_variants(cx.db).variants.values().map(|v| cx.db.const_eval_discriminant(v.0).map(|d| d as u128).map_err(|e| format!("discriminant : {e:?}"))).collect()
}
pub fn trunc(v: u128, size: u8) -> u128 { if size >= 16 { v } else { v & ((1u128 << (size as u32 * 8)) - 1) } }

pub fn num<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Num> {
    Ok(match t.kind() {
        TyKind::Int(_) => Num { kind: Kind::I, size: cx.size(t)? as u8 },
        TyKind::Float(_) => Num { kind: Kind::F, size: cx.size(t)? as u8 },
        TyKind::RawPtr(..) | TyKind::Ref(..) if cx.size(t)? == 16 => Num { kind: Kind::Fat, size: 16 },
        _ => { let n = cx.size(t)?; if n > 16 { bail!("scalaire attendu : {t:?}") } Num { kind: Kind::U, size: n as u8 } }
    })
}

/// À quoi correspond l'appel de `f` avec ces types ?
pub fn resolve<'db>(cx: &Cx<'db>, f: FunctionId, ga: GenericArgs<'db>) -> Res<To<'db>> {
    let li = cx.it().lang_items();
    // `drop_glue` a un corps vide dans la bibliothèque : le compilateur le remplace.
    let fname = FunctionSignature::of(cx.db, f).name.as_str().to_owned();
    let is_core = || f.lookup(cx.db).module(cx.db).krate(cx.db).data(cx.db).origin.is_lang();
    if (Some(f) == li.DropInPlace || fname == "drop_glue" && is_core()) && let Some(t) = ga.as_slice()[0].ty() { return Ok(To::Inst(Inst::Drop(t))); }
    if is_dyn_method(cx.it(), cx.env.param_env, f, ga).is_some() { return Ok(To::Dyn); }
    // Enveloppe de `const_panic!` : rust-analyzer n'en résout pas le corps, qui ne fait que paniquer.
    if fname == "do_panic" && is_core() { return Ok(To::Panic("panique de la bibliothèque standard")); }
    let container = f.lookup(cx.db).container;
    if let ItemContainerId::TraitId(t) = container {
        let self_ty = ga.as_slice()[0].expect_ty();
        let by_value = Some(t) == li.FnOnce || Some(t) == li.AsyncFnOnce;
        let call = by_value || [li.FnMut, li.Fn, li.AsyncFnMut, li.AsyncFn].contains(&Some(t));
        if call && matches!(self_ty.kind(), TyKind::Closure(..) | TyKind::CoroutineClosure(..) | TyKind::FnDef(..) | TyKind::FnPtr(..)) {
            let args = ga.as_slice()[1].expect_ty();
            if let TyKind::CoroutineClosure(..) = self_ty.kind() {
                let kind = if by_value { ClosureKind::FnOnce } else if Some(t) == li.Fn || Some(t) == li.AsyncFn { ClosureKind::Fn } else { ClosureKind::FnMut };
                return Ok(To::Inst(Inst::CallShim { self_ty, args, ret: crate::coroutine::called(cx, self_ty, kind)?, by_value }));
            }
            let sig = match self_ty.kind() {
                TyKind::Closure(_, a) => a.as_closure().sig(),
                _ => self_ty.callable_sig(cx.it()).ok_or("signature d'appel")?,
            };
            return Ok(To::Inst(Inst::CallShim { self_ty, args, ret: cx.open(sig).output(), by_value }));
        }
        if Some(f) == li.FuturePoll && let Some((c, m, a)) = crate::coroutine::of(self_ty) { return Ok(To::Inst(Inst::Poll(c, m, a))); }
        let (g, gargs) = cx.db.lookup_impl_method(cx.env, f, ga);
        let (g, gargs) = match g {
            Either::Left(g) if g == f => match cx.parent_impl(t, f, ga) { Some((g, a)) => (Either::Left(g), a), None => (Either::Left(g), gargs) },
            g => (g, gargs),
        };
        let gargs = cx.norm(gargs);
        let method = FunctionSignature::of(cx.db, f).name.as_str().to_owned();
        let derived = |k| Ok(To::Inst(Inst::Derive(k, f, self_ty, ga)));
        match g {
            Either::Right(_) => return derived(match method.as_str() {
                "clone" => Derived::Clone, "default" => Derived::Default, "fmt" => Derived::Debug, "hash" => Derived::Hash,
                "cmp" => Derived::Cmp, "partial_cmp" => Derived::PartialCmp, "eq" => Derived::Eq, m => bail!("dérivation de {m}"),
            }),
            Either::Left(g) if g == f && !FunctionSignature::of(cx.db, f).has_body() => {
                if method == "clone" { return derived(Derived::Clone); }
                bail!("aucune implémentation de {method} pour {self_ty:?}")
            }
            Either::Left(g) => return Ok(To::Inst(Inst::Fn(g, gargs))),
        }
    }
    if let ItemContainerId::ExternBlockId(_) = container { match fname.as_str() {
        "panic_impl" => return crate::find::function(cx.db, LangCrateOrigin::Std, &["panicking", "panic_handler"]).map(|f| To::Inst(Inst::Fn(f, GenericArgs::empty()))).ok_or_else(|| "panic_handler introuvable".into()),
        "__rust_start_panic" => return Ok(To::Inst(Inst::StartPanic)),
        _ => {}
    } }
    let sig = FunctionSignature::of(cx.db, f);
    if FunctionSignature::is_intrinsic(cx.db, f) || matches!(container, ItemContainerId::ExternBlockId(_)) || !sig.has_body() { return Ok(To::Native(f, ga)); }
    // Fonctions créées par `syscall!`, ou qui utilisent `dlsym!` : rust-analyzer perd les macros imbriquées.
    if is_core() && (matches!(fname.as_str(), "min_stack_size" | "__cpuid" | "__cpuid_count" | "_xgetbv") || crate::find::made_by(cx.db, f, "syscall")) { return Ok(To::Native(f, ga)); }
    // Appels système en assembleur, sans passer par la libc.
    if crate::intrinsics::raw_syscall(&fname) && f.krate(cx.db).extra_data(cx.db).display_name.as_ref().is_some_and(|n| n.canonical_name().as_str() == "rustix") { return Ok(To::Native(f, ga)); }
    Ok(To::Inst(Inst::Fn(f, ga)))
}

/// Sauts qui referment une boucle : (origine, tête).
fn back_edges(body: &Body<'_>) -> Vec<(Block, Block)> {
    let succ = |b: Block| { let mut v = vec![]; crate::elaborate::succ(&body.blocks[b as usize].term, |t| v.push(t)); v };
    let (mut state, mut out) = (vec![0u8; body.blocks.len()], vec![]);
    let mut todo = vec![(0, succ(0))];
    state[0] = 1;
    while let Some((b, v)) = todo.last_mut() {
        let b = *b;
        match v.pop() {
            Some(t) => match state[t as usize] { 0 => { state[t as usize] = 1; todo.push((t, succ(t))); } 1 => out.push((b, t)), _ => {} },
            None => { state[b as usize] = 2; todo.pop(); }
        }
    }
    out
}

struct Gen<'m, 'db> {
    m: &'m Machine<'db>, cx: &'m Cx<'db>, ga: GenericArgs<'db>,
    tys: Vec<Ty<'db>>, offs: Vec<u32>, ops: Vec<Op<'db>>,
    /// Paniques des vérifications, et numéro du premier de leurs blocs.
    cold: Vec<(Check, u32, At)>, blocks: usize,
    /// Registre qui reçoit la position de l'appelant (`#[track_caller]`).
    caller: Option<u32>,
    owner: Option<hir_ty::InferBodyId<'db>>,
}

pub fn generate<'db>(m: &Machine<'db>, inst: Inst<'db>, body: &Body<'db>, ga: GenericArgs<'db>, name: String) -> Res<Code<'db>> {
    let cx = &m.cx;
    for (want, got) in &body.same {
        let (want, got) = (cx.subst(*want, ga), cx.subst(*got, ga));
        if cx.erase(want) != cx.erase(got) { bail!("types incohérents : {want:?} attendu, {got:?} trouvé"); }
    }
    let tys: Vec<Ty<'db>> = body.locals.iter().map(|t| cx.subst(*t, ga)).collect();
    let (mut at, mut align) = (0usize, 16usize);
    let mut offs = vec![];
    for t in &tys {
        // Un registre au type non dimensionné ou inconnu n'est utilisable par aucune instruction atteinte.
        let (s, a) = match cx.layout(*t) { Ok(l) if l.is_sized() => (l.size.bytes_usize(), l.align.bytes() as usize), Ok(_) => (0, 1), Err(e) if matches!(t.kind(), TyKind::Error(_)) || offs.is_empty() => return Err(e), Err(_) => (0, 1) };
        align = align.max(a);
        at = at.next_multiple_of(a);
        offs.push(at as u32);
        at += s;
    }
    let caller = matches!(inst, Inst::Fn(f, _) if m.tracked(f)).then(|| { let o = at.next_multiple_of(8); at = o + 8; o as u32 });
    let owner = match inst { Inst::Fn(f, _) => Some(DefWithBodyId::FunctionId(f).into()), Inst::Const(c, _) => Some(DefWithBodyId::ConstId(c).into()), Inst::Static(s) => Some(DefWithBodyId::StaticId(s).into()), Inst::Inline(o, ..) => Some(o), Inst::Closure(c, _) => Some(c.loc(cx.db).owner), Inst::Poll(c, ..) => Some(c.loc(cx.db).owner), Inst::Drop(t) => crate::coroutine::of(t).map(|c| c.0.loc(cx.db).owner), _ => None };
    let mut g = Gen { m, cx, ga, tys, offs, ops: vec![], cold: vec![], blocks: body.blocks.len(), caller, owner };
    let mut starts = vec![];
    for b in &body.blocks {
        starts.push(g.ops.len() as u32);
        let done = b.stmts.iter().try_for_each(|s| g.stmt(s)).and_then(|()| g.term(&b.term));
        if let Err(e) = done { g.ops.push(Op::Trap(e)); }
    }
    for i in 0..g.cold.len() {
        let (check, unwind, at) = g.cold[i];
        starts.push(g.ops.len() as u32);
        if let Err(e) = g.panic_call(check, unwind, at, (g.blocks + 2 * i + 1) as u32) { g.ops.push(Op::Trap(e)); }
        starts.push(g.ops.len() as u32);
        g.ops.push(Op::Unreachable);
    }
    for (b, t) in back_edges(body) {
        let end = starts.get(b as usize + 1).map_or(g.ops.len(), |e| *e as usize);
        if let Some(op @ Op::Jump(_)) = g.ops.get_mut(end - 1) && matches!(op, Op::Jump(x) if *x == t) { *op = Op::Loop(t); }
    }
    let fix = |b: &mut u32| if *b != NONE { *b = starts[*b as usize] };
    for op in &mut g.ops {
        match op {
            Op::Jump(b) | Op::Loop(b) => fix(b),
            Op::Switch { cases, other, .. } => { cases.iter_mut().for_each(|c| fix(&mut c.1)); fix(other); }
            Op::Assert { fail, .. } => fix(fail),
            Op::Raise { unwind, .. } => fix(unwind),
            Op::Call { next, unwind, .. } | Op::CallPtr { next, unwind, .. } | Op::DropAt { next, unwind, .. } => { fix(next); fix(unwind); }
            Op::CallDyn(d) => { fix(&mut d.next); fix(&mut d.unwind); }
            Op::Catch { next, .. } => fix(next),
            _ => {}
        }
    }
    if crate::ty::has_future(g.tys[0]) { m.entry(inst).gives.set(Some(g.tys[0])); }
    let mut args = (1..=body.args).map(|i| Ok((g.offs[i], cx.size(g.tys[i])?))).collect::<Res<Vec<_>>>()?;
    args.extend(caller.map(|c| (c, 8)));
    let ret = cx.size(g.tys[0])?;
    let mut locals: Vec<(u32, u32)> = g.offs.iter().enumerate().filter_map(|(i, o)| { let e = g.offs.get(i + 1).copied().or(caller).unwrap_or(at as u32); (e > *o).then_some((*o, e - o)) }).collect();
    locals.extend(caller.map(|c| (c, 8)));
    locals.sort();
    // Le résultat d'une constante peut contenir l'adresse d'un de ses temporaires, que rustc prolonge alors sans fin :
    // `&[NOM.as_str()]` dans une statique.
    let keep = body.keep || matches!(inst, Inst::Const(..) | Inst::Static(_) | Inst::Inline(..)) && body.blocks.iter().flat_map(|b| &b.stmts).any(|s| matches!(&s.rv, Rvalue::Addr(p) if !p.proj.iter().any(|p| matches!(p, Proj::Deref))));
    Ok(Code { keep, starts, locals, hits: Shared::new(0), stale: Shared::new(false), addr: Default::default(), heads: vec![], jit: Default::default(), entry: Shared::new(None), opt: None, osr: vec![], inlined: vec![],
         ops: g.ops, frame: at.next_multiple_of(16).max(16), align, args, ret, name })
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
                _ => if o != 0 { steps.push(Step::Off(o)) },
            };
            match *x {
                Proj::Deref => steps.push(if self.cx.tail(nt).is_some() { Step::DerefFat } else { Step::Deref }),
                Proj::Field(v, i) => {
                    let o = self.field_off(t, v, i)?;
                    if self.cx.tail(t).is_some_and(|t| matches!(t.kind(), TyKind::Dynamic(..))) && self.cx.tail(nt).is_some() { steps.push(Step::DynOff(o)); } else { off(o, &mut steps); }
                }
                Proj::Index(l) => steps.push(Step::Index { local: self.offs[l as usize], stride: self.cx.size(nt)? }),
                Proj::ConstIndex { offset, from_end: false } => off(offset as usize * self.cx.size(nt)?, &mut steps),
                Proj::ConstIndex { offset, from_end: true } => steps.push(Step::FromEnd { offset: offset as usize, stride: self.cx.size(nt)? }),
                Proj::Subslice { from, to } => {
                    let stride = self.cx.size(self.cx.proj_ty(t, &Proj::ConstIndex { offset: 0, from_end: false })?)?;
                    if t.is_array() { off(from as usize * stride, &mut steps) } else { steps.push(Step::Sub { from: from as usize, cut: (from + to) as usize, stride }) }
                }
            }
            t = nt;
        }
        Ok((Lp { base, steps: steps.into() }, t))
    }
    fn field_off(&self, t: Ty<'db>, v: Option<u32>, i: u32) -> Res<usize> { field_off(self.cx, t, v, i) }
    fn at(d: &Lp, o: usize) -> Lp {
        let mut d = d.clone();
        if d.steps.is_empty() { d.base += o as u32; } else if o != 0 { let mut s = d.steps.to_vec(); s.push(Step::Off(o)); d.steps = s.into(); }
        d
    }
    fn val(&self, o: &Operand<'db>) -> Res<(Val, Ty<'db>)> {
        Ok(match o {
            Operand::Copy(p) | Operand::Move(p) => { let (p, t) = self.place(p)?; (Val::P(p), t) }
            Operand::Const(c, t) => {
                let t = self.cx.subst(*t, self.ga);
                (match c {
                    Const::Bits(b) => Val::C(trunc(*b, self.cx.size(t)?.min(16) as u8)),
                    Const::Zst => Val::C(0),
                    Const::Str(s) => {
                        let (p, n) = (self.m.leak(s) as u128, s.len() as u128);
                        if self.cx.size(t)? == 16 { Val::C(p | n << 64) } else { Val::C(p) }
                    }
                    Const::Item(c, a) => {
                        let (c, a) = lookup_impl_const(&self.cx.infcx, self.cx.env.param_env, *c, self.cx.subst(*a, self.ga));
                        Val::M(self.m.constant(Inst::Const(c, self.cx.norm(a)))?)
                    }
                    Const::Static(s) if StaticSignature::of(self.cx.db, *s).flags.contains(StaticFlags::EXTERN) => Val::C(self.m.extern_static(*s)? as u128),
                    Const::Static(s) => Val::C(self.m.constant(Inst::Static(*s))? as u128),
                    Const::Inline(o, e) => Val::M(self.m.constant(Inst::Inline(*o, *e, false, self.ga))?),
                    Const::Promoted(o, e) => Val::C(self.m.constant(Inst::Inline(*o, *e, true, self.ga))? as u128),
                    Const::Offset(t, names) => {
                        let (mut t, mut off) = (self.cx.subst(*t, self.ga), 0);
                        for n in names.iter() {
                            let (i, next) = match t.kind() {
                                TyKind::Tuple(ts) => { let i = n.parse::<usize>().map_err(|e| e.to_string())?; (i as u32, ts.as_slice()[i]) }
                                TyKind::Adt(a, args) => {
                                    let v: VariantId = match a.def_id() { hir_def::AdtId::StructId(s) => s.into(), hir_def::AdtId::UnionId(u) => u.into(), _ => bail!("offset_of! dans une énumération") };
                                    let i = v.fields(self.cx.db).field(&crate::ty::name(n)).ok_or("champ d'offset_of! inconnu")?.into_raw().into_u32();
                                    (i, self.cx.field_of(v, i, args))
                                }
                                k => bail!("offset_of! sur {k:?}"),
                            };
                            off += self.field_off(t, None, i)?;
                            t = next;
                        }
                        Val::C(off as u128)
                    }
                    Const::Param(c) => {
                        let c = self.cx.subst(*c, self.ga);
                        match c.kind() {
                            ConstKind::Value(v) => Val::C(v.value.inner().to_leaf().to_bits_unchecked()),
                            _ => Val::C(self.cx.len(c)? as u128),
                        }
                    }
                }, t)
            }
        })
    }
    fn num(&self, t: Ty<'db>) -> Res<Num> { num(self.cx, t) }

    fn stmt(&mut self, s: &Stmt<'db>) -> Res<()> {
        let (d, dt) = self.place(&s.dest)?;
        if let Rvalue::Use(Operand::Const(Const::Static(x), _)) = &s.rv && crate::find::static_info(self.cx.db, *x).thread_local {
            let p = self.m.constant(Inst::Static(*x))?;
            let l = self.cx.layout(self.cx.deref_ty(dt)?)?;
            let l = std::alloc::Layout::from_size_align(l.size.bytes_usize().max(1), l.align.bytes() as usize).map_err(|e| e.to_string())?;
            let m = crate::interp::Handle::new(self.m);
            self.ops.push(Op::Native { f: std::rc::Rc::new(move |_, d| unsafe { *(d as *mut *mut u8) = m.get().local(p, l); Ok(()) }), args: [].into(), sizes: [].into(), d, ret: 8, direct: None });
            return Ok(());
        }
        let op = match &s.rv {
            Rvalue::Use(o) => { let (s, _) = self.val(o)?; Op::Copy { d, s, n: self.cx.size(dt)? } }
            Rvalue::Addr(p) => { let (p, t) = self.place(p)?; Op::Addr { d, p, fat: self.cx.tail(t).is_some() } }
            Rvalue::Bin(op, a, b) => { let ((a, t), (b, u)) = (self.val(a)?, self.val(b)?); Op::Bin { op: *op, t: self.num(t)?, u: self.num(u)?, d, a, b } }
            Rvalue::Checked(op, a, b) => { let ((a, t), (b, u)) = (self.val(a)?, self.val(b)?); Op::Checked { op: *op, t: self.num(t)?, u: self.num(u)?, f: Self::at(&d, self.field_off(dt, None, 1)?), d: Self::at(&d, self.field_off(dt, None, 0)?), a, b } }
            Rvalue::BytesEq(a, b) => {
                let ((a, t), (b, _)) = (self.val(a)?, self.val(b)?);
                let len = match self.cx.deref_ty(t)?.kind() { TyKind::Array(_, n) => Some(self.cx.len(n)? as usize), _ => None };
                Op::BytesEq { d, a, b, len }
            }
            Rvalue::Un(op, a) => { let (a, t) = self.val(a)?; let mut n = self.num(t)?; if t.is_bool() { n.size = 0; } Op::Un { op: *op, t: n, d, a } }
            Rvalue::Cast(k, a) => { let (a, t) = self.val(a)?; return self.cast(*k, d, dt, a, t); }
            Rvalue::Aggregate(None, os) if crate::coroutine::of(dt).is_some() => {
                // Un futur jamais lancé : ses captures, et l'état 0.
                let (up, at) = (self.cx.field_ty(dt, None, UPVARS)?, self.field_off(dt, None, UPVARS)?);
                for (i, o) in os.iter().enumerate() {
                    let (s, t) = self.val(o)?;
                    let n = self.cx.size(t)?;
                    if n != 0 { self.ops.push(Op::Copy { d: Self::at(&d, at + self.field_off(up, None, i as u32)?), s, n }); }
                }
                Op::Copy { d: Self::at(&d, self.field_off(dt, None, STATE)?), s: Val::C(0), n: 4 }
            }
            Rvalue::Aggregate(v, os) => {
                let variant = match v { Some(VariantId::EnumVariantId(v)) => Some(v.index(self.cx.db) as u32), _ => None };
                for (i, o) in os.iter().enumerate() {
                    let (s, t) = self.val(o)?;
                    let n = self.cx.size(t)?;
                    let o = if dt.is_array() { i * n } else { self.field_off(dt, variant, i as u32)? };
                    if n != 0 { self.ops.push(Op::Copy { d: Self::at(&d, o), s, n }); }
                }
                let Some(variant) = variant else { return Ok(()) };
                let tag = tag_of(self.cx, dt, self.cx.layout(dt)?)?;
                if let Enc::Single(_) = tag.enc { return Ok(()); }
                Op::SetTag { d, tag: Box::new(tag), variant }
            }
            Rvalue::Union(i, o) => { let (s, t) = self.val(o)?; Op::Copy { d: Self::at(&d, self.field_off(dt, None, *i)?), s, n: self.cx.size(t)? } }
            Rvalue::Repeat(o) => {
                let TyKind::Array(_, n) = dt.kind() else { bail!("répétition") };
                let count = self.cx.len(n)? as usize;
                if count == 0 { return Ok(()); }
                let (s, t) = self.val(o)?;
                Op::Repeat { d, s, n: self.cx.size(t)?, count }
            }
            Rvalue::Variant(p) | Rvalue::Discr(p) => {
                let (p, t) = self.place(p)?;
                let tag = Box::new(tag_of(self.cx, t, self.cx.layout(t)?)?);
                let discr = if let Rvalue::Discr(_) = s.rv { Some(discriminants(self.cx, t)?.into()) } else { None };
                Op::Variant { d, p, tag, discr, size: self.cx.size(dt)? as u8 }
            }
            Rvalue::Len(p) => { let (p, t) = self.place(p)?; let fixed = match t.kind() { TyKind::Array(_, n) => Some(self.cx.len(n)? as usize), _ => None }; Op::Len { d, p, fixed } }
        };
        if !matches!(op, Op::Copy { n: 0, .. }) { self.ops.push(op); }
        Ok(())
    }

    fn cast(&mut self, k: Cast, d: Lp, to: Ty<'db>, a: Val, from: Ty<'db>) -> Res<()> {
        let op = match k {
            Cast::Bits => Op::Copy { d, s: a, n: self.cx.size(to)? },
            Cast::FnPtr => {
                let e = match from.kind() {
                    TyKind::FnDef(def, ga) => match def.0 {
                        CallableDefId::FunctionId(f) => match resolve(self.cx, f, ga)? { To::Inst(i) => i, To::Native(f, _) => { let p = self.symbol(f)?; self.ops.push(Op::Copy { d, s: Val::C(p as u128), n: 8 }); return Ok(()); } _ => bail!("pointeur vers une fonction virtuelle") },
                        CallableDefId::StructId(s) => self.ctor(s.into(), from)?,
                        CallableDefId::EnumVariantId(v) => self.ctor(v.into(), from)?,
                    },
                    TyKind::Closure(..) => Inst::ClosurePtr(from),
                    k => bail!("pointeur de fonction depuis {k:?}"),
                };
                { let p = self.m.pointer(self.m.entry(e), || crate::ffi::sig_of(self.cx, to)); Op::Copy { d, s: Val::C(p as u128), n: 8 } }
            }
            Cast::Unsize => return self.unsize(d, to, a, from),
            Cast::As => {
                let (f, t) = (self.num(from)?, self.num(to)?);
                match (f.kind, t.kind) {
                    (Kind::Fat, Kind::Fat) => Op::Copy { d, s: a, n: 16 },
                    // Un pointeur large perd ses métadonnées.
                    (Kind::Fat, _) => Op::Copy { d, s: a, n: t.size.min(8) as usize },
                    _ => Op::Conv { from: f, to: t, d, a },
                }
            }
        };
        self.ops.push(op);
        Ok(())
    }
    fn ctor(&self, v: VariantId, f: Ty<'db>) -> Res<Inst<'db>> {
        let sig = f.callable_sig(self.cx.it()).ok_or("signature de constructeur")?;
        Ok(Inst::Ctor(v, self.cx.open(sig).output()))
    }
    fn unsize(&mut self, d: Lp, to: Ty<'db>, a: Val, from: Ty<'db>) -> Res<()> {
        let ptr = |t: Ty<'db>| match t.kind() { TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) => Some(t), _ => None };
        if let (Some(f), Some(t)) = (ptr(from), ptr(to)) {
            if self.cx.tail(f).is_some() { self.ops.push(Op::Copy { d, s: a, n: 16 }); return Ok(()); }
            let meta = self.meta(self.cx.norm(f), self.cx.norm(t))?;
            self.ops.push(Op::Fatten { d, s: a, meta });
            return Ok(());
        }
        if let (TyKind::Pat(f, _), TyKind::Pat(t, _)) = (from.kind(), to.kind()) { return self.unsize(d, t, a, f); }
        // Pointeur intelligent : même structure, un seul champ change.
        let (TyKind::Adt(x, fa), TyKind::Adt(_, ta)) = (from.kind(), to.kind()) else { bail!("conversion {from:?} -> {to:?}") };
        let v = self.cx.variant(x.def_id(), None)?;
        let Val::P(s) = a else { bail!("conversion d'une constante") };
        for i in 0..self.cx.field_count(v) {
            let (f, t) = (self.cx.field_of(v, i, fa), self.cx.field_of(v, i, ta));
            let n = self.cx.size(f)?;
            if n == 0 { continue; }
            let (fd, fs) = (Self::at(&d, self.field_off(to, None, i)?), Val::P(Self::at(&s, self.field_off(from, None, i)?)));
            if f == t { self.ops.push(Op::Copy { d: fd, s: fs, n }); } else { self.unsize(fd, t, fs, f)?; }
        }
        Ok(())
    }
    fn meta(&self, from: Ty<'db>, to: Ty<'db>) -> Res<usize> {
        Ok(match (from.kind(), to.kind()) {
            (TyKind::Array(_, n), TyKind::Slice(_)) => self.cx.len(n)? as usize,
            (_, TyKind::Dynamic(..)) => self.m.vtable(from)? as usize,
            (TyKind::Adt(a, fa), TyKind::Adt(_, ta)) => {
                let v = self.cx.variant(a.def_id(), None)?;
                let i = self.cx.field_count(v) - 1;
                self.meta(self.cx.field_of(v, i, fa), self.cx.field_of(v, i, ta))?
            }
            _ => bail!("métadonnées de {from:?} vers {to:?}"),
        })
    }

    fn term(&mut self, t: &Term<'db>) -> Res<()> {
        let u = |b: &Option<Block>| b.unwrap_or(NONE);
        let op = match t {
            Term::Goto(b) => Op::Jump(*b),
            Term::Switch { op, cases, other } => { let (a, t) = self.val(op)?; Op::Switch { a, t: self.num(t)?, cases: cases.clone().into(), other: *other } }
            Term::Assert { cond, expected, check, target, unwind, at } => {
                let a = self.val(cond)?.0;
                // Deux blocs par vérification, ajoutés à la fin : l'appel qui panique, et sa suite impossible.
                let fail = (self.blocks + 2 * self.cold.len()) as u32;
                self.cold.push((*check, u(unwind), *at));
                self.ops.push(Op::Assert { a, expected: *expected, fail });
                Op::Jump(*target)
            }
            Term::Raise(o) => Op::Raise { a: self.val(o)?.0, unwind: NONE },
            Term::Return => Op::Return,
            Term::Yield { .. } => bail!("suspension hors d'un futur"),
            Term::Resume => Op::Resume,
            Term::Unreachable => Op::Unreachable,
            Term::Drop { place, target, unwind } => {
                let (p, t) = self.place(place)?;
                if !self.cx.needs_drop(t) { Op::Jump(*target) } else {
                    let e = if matches!(t.kind(), TyKind::Dynamic(..)) { None } else { Some(self.m.entry(Inst::Drop(t))) };
                    Op::DropAt { e, p, next: *target, unwind: u(unwind) }
                }
            }
            Term::Call { func, args, dest, target, unwind, at } => {
                let (d, dt) = self.place(dest)?;
                let vals = args.iter().map(|a| self.val(a)).collect::<Res<Vec<_>>>()?;
                let tys: Vec<Ty<'db>> = vals.iter().map(|v| v.1).collect();
                let args: Box<[Val]> = vals.into_iter().map(|v| v.0).collect();
                let sizes: Box<[u32]> = tys.iter().map(|t| self.cx.size(*t).unwrap_or(0) as u32).collect();
                let ret = self.cx.size(dt).unwrap_or(0);
                let (next, unwind) = (*target, u(unwind));
                let to = match func {
                    Callee::Ptr(f) => { let (f, t) = self.val(f)?; let sig = std::rc::Rc::new(crate::ffi::sig_of(self.cx, t)); self.ops.push(Op::CallPtr { f, seen: Default::default(), args, sizes, ret, d, next, unwind, sig }); return Ok(()); }
                    Callee::Inst(i) => To::Inst(self.inst(i)),
                    Callee::Fn(f, ga) => { let ga = self.cx.subst(*ga, self.ga); match resolve(self.cx, *f, ga)? {
                        To::Dyn => {
                            let by_value = matches!(tys[0].kind(), TyKind::Dynamic(..));
                            self.ops.push(Op::CallDyn(Box::new(Dyn { f: *f, ga, args, sizes, ret, by_value, d, next, unwind, seen: Default::default() })));
                            return Ok(());
                        }
                        t => t,
                    } }
                };
                match to {
                    To::Dyn => unreachable!(),
                    To::Panic(text) => {
                        let f = self.cx.it().lang_items().Panic.ok_or("core::panicking::panic introuvable")?;
                        let s = Val::C(self.m.leak(text.as_bytes()) as u128 | (text.len() as u128) << 64);
                        self.call_fn(f, vec![(s, 16)], next, unwind, *at);
                        return Ok(());
                    }
                    To::Inst(i) => {
                        if let Inst::Drop(t) = i {
                            // `drop_in_place(p)` : la glue, ou celle de la vtable.
                            if !self.cx.needs_drop(t) { self.ops.push(Op::Jump(next)); return Ok(()); }
                            if matches!(t.kind(), TyKind::Dynamic(..)) {
                                let Val::P(p) = &args[0] else { bail!("drop_in_place d'une constante") };
                                let mut steps = p.steps.to_vec(); steps.push(Step::DerefFat);
                                self.ops.push(Op::DropAt { e: None, p: Lp { base: p.base, steps: steps.into() }, next, unwind });
                                return Ok(());
                            }
                        }
                        let (mut args, mut sizes) = (args.into_vec(), sizes.into_vec());
                        if let Inst::Fn(f, _) = i && self.m.tracked(f) { args.push(self.location(*at)); sizes.push(8); }
                        Op::Call { e: self.m.entry(i), args: args.into(), sizes: sizes.into(), ret, d, next, unwind }
                    }
                    To::Native(f, ga) => {
                        let sig = FunctionSignature::of(self.cx.db, f);
                        let n = sig.name.as_str().to_owned();
                        match n.as_str() {
                            "caller_location" => {
                                let m = crate::interp::Handle::new(self.m);
                                let f: NativeFn = std::rc::Rc::new(move |a, d| m.get().fill_location(a[0], d));
                                self.ops.push(Op::Native { f, args: [self.location(*at)].into(), sizes: [8].into(), d, ret, direct: None });
                                self.ops.push(Op::Jump(next));
                                return Ok(());
                            }
                            "catch_unwind" => { self.ops.push(Op::Catch { args, d, next }); return Ok(()); }
                            "const_eval_select" => {
                                let i = Inst::CallShim { self_ty: tys[2], args: tys[0], ret: dt, by_value: true };
                                self.ops.push(Op::Call { e: self.m.entry(i), args: Box::new([args[2].clone(), args[0].clone()]), sizes: Box::new([sizes[2], sizes[0]]), ret, d, next, unwind });
                                return Ok(());
                            }
                            _ => {}
                        }
                        if let Some(ops) = intrinsics::simple(self.m, &n, ga, &args, &tys, &d, dt)? { self.ops.extend(ops); self.ops.push(Op::Jump(next)); return Ok(()); }
                        match intrinsics::native(self.m, &n, ga, &tys, dt)? {
                            Some(f) => { self.ops.push(Op::Native { f, args, sizes, d, ret, direct: intrinsics::direct(self.cx, &n, ga)? }); Op::Jump(next) }
                            None if sig.has_body() && FunctionSignature::is_intrinsic(self.cx.db, f) => Op::Call { e: self.m.entry(Inst::Fn(f, ga)), args, sizes, ret, d, next, unwind },
                            // Instruction du processeur : seul son `link_name` la désigne.
                            None if let name = crate::find::symbol(self.cx.db, f, &n) && name.starts_with("llvm.") => {
                                let Some(f) = crate::simd::sse(&name) else { bail!("instruction {name} non prise en charge") };
                                self.ops.push(Op::Native { f, args, sizes, d, ret, direct: None });
                                Op::Jump(next)
                            }
                            None => {
                                let target = self.symbol(f)?;
                                let s = crate::ffi::Sig::new(self.cx, &tys, dt, false)?;
                                let m = crate::interp::Handle::new(self.m);
                                self.ops.push(Op::Native { f: std::rc::Rc::new(move |a, d| unsafe { s.call(m, target, a, d) }), args, sizes, d, ret, direct: None });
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
    fn symbol(&self, f: FunctionId) -> Res<usize> { self.m.extern_fn(f) }
    /// Position donnée à un appel : celle de notre appelant si nous sommes `#[track_caller]`.
    fn location(&self, at: At) -> Val {
        match (self.caller, self.owner, at) {
            (Some(c), ..) => Val::P(Lp { base: c, steps: [].into() }),
            (_, Some(o), Some(e)) => Val::C(self.m.location(o, e) as u128),
            _ => Val::C(0),
        }
    }
    fn call_fn(&mut self, f: FunctionId, args: Vec<(Val, u32)>, next: u32, unwind: u32, at: At) {
        let (mut args, mut sizes): (Vec<Val>, Vec<u32>) = args.into_iter().unzip();
        if self.m.tracked(f) { args.push(self.location(at)); sizes.push(8); }
        self.ops.push(Op::Call { e: self.m.entry(Inst::Fn(f, GenericArgs::empty())), args: args.into(), sizes: sizes.into(), d: Lp { base: 0, steps: [].into() }, ret: 0, next, unwind });
    }
    fn panic_call(&mut self, check: Check, unwind: u32, at: At, next: u32) -> Res<()> {
        let slot = |l: Local| (Val::P(Lp { base: self.offs[l as usize], steps: [].into() }), 8);
        if let Check::Bounds(i, n) = check {
            let f = self.cx.it().lang_items().PanicBoundsCheck.ok_or("panic_bounds_check introuvable")?;
            let args = vec![slot(i), slot(n)];
            self.call_fn(f, args, next, unwind, at);
            return Ok(());
        }
        let name = match check {
            Check::Overflow(b) => match b { Bin::Add => "add_overflow", Bin::Sub => "sub_overflow", Bin::Mul => "mul_overflow", Bin::Div => "div_overflow", Bin::Rem => "rem_overflow", Bin::Shl => "shl_overflow", _ => "shr_overflow" },
            Check::NegOverflow => "neg_overflow", Check::DivZero => "div_by_zero", Check::RemZero => "rem_by_zero", Check::Resumed => "async_fn_resumed", Check::ResumedPanic => "async_fn_resumed_panic", Check::Bounds(..) => unreachable!(),
        };
        let name = format!("panic_const_{name}");
        let f = crate::find::function(self.cx.db, LangCrateOrigin::Core, &["panicking", "panic_const", &name]).ok_or_else(|| format!("{name} introuvable"))?;
        self.call_fn(f, vec![], next, unwind, at);
        Ok(())
    }
    fn inst(&self, i: &Inst<'db>) -> Inst<'db> {
        match *i { Inst::Closure(c, a) => Inst::Closure(c, self.cx.subst(a, self.ga)), i => i }
    }
}

pub fn field_off<'db>(cx: &Cx<'db>, t: Ty<'db>, v: Option<u32>, i: u32) -> Res<usize> {
    let l = cx.layout(t)?;
    Ok(match (&l.variants, v) {
        (Variants::Multiple { variants, .. }, Some(v)) => variants[RustcEnumVariantIdx(v as usize)].field_offsets.iter().nth(i as usize).ok_or("champ hors du layout")?.bytes_usize(),
        _ => if (i as usize) < l.fields.count() { l.fields.offset(i as usize).bytes_usize() } else { 0 },
    })
}

impl std::fmt::Debug for Op<'_> {
    fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let u = |u: &u32| if *u == NONE { String::new() } else { format!(" déroule {u}") };
        match self {
            Op::Copy { d, s, n } => write!(o, "{d:?} = {s:?} ({n})"),
            Op::Addr { d, p, .. } => write!(o, "{d:?} = &{p:?}"),
            Op::Bin { op, d, a, b, t, .. } => write!(o, "{d:?} = {op:?}{} {a:?}, {b:?}", t.size),
            Op::Checked { op, d, f, a, b, .. } => write!(o, "{d:?}, {f:?} = {op:?}? {a:?}, {b:?}"),
            Op::BytesEq { d, a, b, .. } => write!(o, "{d:?} = octets {a:?} == {b:?}"),
            Op::Yield => write!(o, "cède"),
            Op::Load { d, p, n } => write!(o, "{d:?} = atomique *{p:?} ({n})"),
            Op::Store { p, s, n } => write!(o, "atomique *{p:?} = {s:?} ({n})"),
            Op::Un { op, d, a, .. } => write!(o, "{d:?} = {op:?} {a:?}"),
            Op::Conv { d, a, from, to } => write!(o, "{d:?} = {a:?} {from:?} -> {to:?}"),
            Op::Fatten { d, s, meta } => write!(o, "{d:?} = {s:?}, {meta}"),
            Op::Repeat { d, s, n, count } => write!(o, "{d:?} = [{s:?} ({n}); {count}]"),
            Op::SetTag { d, variant, .. } => write!(o, "variante {d:?} = {variant}"),
            Op::Variant { d, p, .. } => write!(o, "{d:?} = variante {p:?}"),
            Op::Len { d, p, fixed } => write!(o, "{d:?} = len {p:?} {fixed:?}"),
            Op::Jump(t) => write!(o, "saute {t}"),
            Op::Loop(t) => write!(o, "boucle {t}"),
            Op::Fast { f, k } => write!(o, "rapide {f:p} {k:?}"),
            Op::FastBr { k, yes, no, .. } => write!(o, "rapide {k:?} ? {yes} : {no}"),
            Op::FastOv { k, fail, .. } => write!(o, "rapide {k:?} sinon {fail}"),
            Op::FastAssert { k, expected, fail, .. } => write!(o, "vérifie {k:?} == {expected} sinon {fail}"),
            Op::Switch { a, cases, other, .. } => write!(o, "selon {a:?} {cases:?} sinon {other}"),
            Op::Assert { a, expected, fail } => write!(o, "vérifie {a:?} == {expected} sinon {fail}"),
            Op::Call { e, args, d, next, unwind, .. } => write!(o, "{d:?} = appel {} {args:?} -> {next}{}", e.code.get().map_or("?", |c| &c.name), u(unwind)),
            Op::CallPtr { f, args, d, next, unwind, .. } => write!(o, "{d:?} = appel *{f:?} {args:?} -> {next}{}", u(unwind)),
            Op::CallDyn(y) => write!(o, "{:?} = appel virtuel {:?} -> {}{}", y.d, y.args, y.next, u(&y.unwind)),
            Op::DropAt { p, next, unwind, .. } => write!(o, "détruit {p:?} -> {next}{}", u(unwind)),
            Op::Native { args, d, .. } => write!(o, "{d:?} = natif {args:?}"),
            Op::Catch { next, .. } => write!(o, "attrape -> {next}"),
            Op::Raise { a, unwind } => write!(o, "panique {a:?}{}", u(unwind)),
            Op::Return => write!(o, "retour"), Op::Resume => write!(o, "poursuit"), Op::Unreachable => write!(o, "inatteignable"), Op::Tick(b) => write!(o, "tour {b}"), Op::Jit { entry, .. } => write!(o, "machine {entry}"), Op::Failed => write!(o, "échec"), Op::Trap(m) => write!(o, "erreur {m}"),
        }
    }
}
impl std::fmt::Debug for Lp { fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(o, "@{}", self.base)?; for s in &self.steps { write!(o, ".{s:?}")?; } Ok(()) } }
impl std::fmt::Debug for Val { fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { match self { Val::P(p) => write!(o, "{p:?}"), Val::C(c) => write!(o, "#{c:#x}"), Val::M(p) => write!(o, "*{p:p}") } } }
