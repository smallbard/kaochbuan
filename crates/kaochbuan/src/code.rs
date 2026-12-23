//! Instanciation : l'IL générique devient du code résolu (offsets, tailles, cibles d'appel).
use std::cell::{Cell, RefCell};

use either::Either;
use hir_def::{CallableDefId, FunctionId, HasModule, ItemContainerId, Lookup, VariantId, attrs::AttrFlags, signatures::FunctionSignature};
use hir_ty::{
    layout::{Layout, RustcEnumVariantIdx, TagEncoding, Variants},
    method_resolution::{is_dyn_method, lookup_impl_const},
    next_solver::{ConstKind, GenericArgs, Ty, TyKind},
};
use rustc_type_ir::inherent::{GenericArgs as _, IntoKind};

use crate::{Res, bail, il::*, interp::Machine, intrinsics::{self, NativeFn}, ty::Cx};

pub const NONE: u32 = u32::MAX;

/// Accès mémoire : base dans le cadre, puis étapes.
#[derive(Debug, Clone)]
pub struct Lp { pub base: u32, pub steps: Box<[Step]> }
#[derive(Debug, Clone, Copy)]
pub enum Step {
    Off(usize), Deref, DerefFat,
    Index { local: u32, stride: usize },
    FromEnd { offset: usize, stride: usize },
    Sub { from: usize, cut: usize, stride: usize },
    /// Champ final `dyn` : aligné selon la vtable.
    DynOff(usize),
}
#[derive(Debug, Clone)]
pub enum Val { P(Lp), C(u128), M(*const u8) }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind { U, I, F, Fat }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Num { pub kind: Kind, pub size: u8 }

/// Lecture et écriture du discriminant.
#[derive(Debug)]
pub struct Tag { pub off: usize, pub size: u8, pub enc: Enc }
#[derive(Debug)]
pub enum Enc {
    /// Valeur du discriminant de chaque variante.
    Direct(Box<[u128]>),
    Niche { untagged: u32, first: u32, last: u32, start: u128 },
    Single(u32),
}

pub enum Op<'db> {
    Copy { d: Lp, s: Val, n: usize },
    Addr { d: Lp, p: Lp, fat: bool },
    Bin { op: Bin, t: Num, u: Num, d: Lp, a: Val, b: Val },
    Checked { op: Bin, t: Num, u: Num, d: Lp, val: usize, flag: usize, a: Val, b: Val },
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
    Switch { a: Val, t: Num, cases: Box<[(u128, u32)]>, other: u32 },
    Assert { a: Val, expected: bool, check: Check, unwind: u32 },
    Call { e: &'db Entry<'db>, args: Box<[Val]>, d: Lp, next: u32, unwind: u32 },
    CallPtr { f: Val, args: Box<[Val]>, d: Lp, next: u32, unwind: u32 },
    CallDyn(Box<Dyn<'db>>),
    DropAt { e: Option<&'db Entry<'db>>, p: Lp, next: u32, unwind: u32 },
    Native { f: NativeFn, args: Box<[Val]>, d: Lp },
    Catch { args: Box<[Val]>, d: Lp, next: u32 },
    Panic { msg: String, unwind: u32 },
    Return, Resume, Unreachable,
    /// Code non traduit : l'erreur n'apparaît que si on l'atteint.
    Trap(String),
}
pub struct Dyn<'db> {
    pub f: FunctionId, pub ga: GenericArgs<'db>, pub args: Box<[Val]>, pub by_value: bool, pub d: Lp, pub next: u32, pub unwind: u32,
    /// Cibles déjà vues à ce site d'appel, par vtable.
    pub seen: RefCell<Vec<(usize, &'db Entry<'db>)>>,
}

pub struct Code<'db> { pub ops: Vec<Op<'db>>, pub frame: usize, pub align: usize, pub args: Vec<(u32, usize)>, pub ret: usize, pub name: String }

/// Case de la table des fonctions : l'appelant garde l'adresse, le code derrière peut changer.
pub struct Entry<'db> { pub inst: Inst<'db>, pub code: Cell<Option<&'db Code<'db>>> }

pub enum To<'db> { Inst(Inst<'db>), Dyn, Native(FunctionId, GenericArgs<'db>), Panic(&'static str), Cleanup }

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
    if Some(f) == li.PanicFmt || Some(f) == li.BeginPanic { return Ok(To::Panic("panique explicite")); }
    // `drop_glue` a un corps vide dans la bibliothèque : le compilateur le remplace.
    let fname = FunctionSignature::of(cx.db, f).name.as_str().to_owned();
    let is_core = || f.lookup(cx.db).module(cx.db).krate(cx.db).data(cx.db).origin.is_lang();
    if (Some(f) == li.DropInPlace || fname == "drop_glue" && is_core()) && let Some(t) = ga.as_slice()[0].ty() { return Ok(To::Inst(Inst::Drop(t))); }
    if is_dyn_method(cx.it(), cx.env.param_env, f, ga).is_some() { return Ok(To::Dyn); }
    // Enveloppe de `const_panic!` : rust-analyzer n'en résout pas le corps, qui ne fait que paniquer.
    if fname == "do_panic" && is_core() { return Ok(To::Panic("panique de la bibliothèque standard")); }
    // Récupération d'une panique par `catch_unwind` : la charge vient de la machine.
    if fname == "cleanup" && is_core() && FunctionSignature::of(cx.db, f).has_body() { return Ok(To::Cleanup); }
    let container = f.lookup(cx.db).container;
    if let ItemContainerId::TraitId(t) = container {
        let self_ty = ga.as_slice()[0].expect_ty();
        let by_value = Some(t) == li.FnOnce;
        if (by_value || Some(t) == li.FnMut || Some(t) == li.Fn) && matches!(self_ty.kind(), TyKind::Closure(..) | TyKind::FnDef(..) | TyKind::FnPtr(..)) {
            let args = ga.as_slice()[1].expect_ty();
            let sig = match self_ty.kind() {
                TyKind::Closure(_, a) => a.as_closure().sig(),
                _ => self_ty.callable_sig(cx.it()).ok_or("signature d'appel")?,
            };
            return Ok(To::Inst(Inst::CallShim { self_ty, args, ret: cx.open(sig).output(), by_value }));
        }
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
    let sig = FunctionSignature::of(cx.db, f);
    if FunctionSignature::is_intrinsic(cx.db, f) || matches!(container, ItemContainerId::ExternBlockId(_)) || !sig.has_body() { return Ok(To::Native(f, ga)); }
    if AttrFlags::query(cx.db, f.into()).contains(AttrFlags::RUSTC_CONST_PANIC_STR) { return Ok(To::Panic("panique explicite")); }
    Ok(To::Inst(Inst::Fn(f, ga)))
}

struct Gen<'m, 'db> {
    m: &'m Machine<'db>, cx: &'m Cx<'db>, ga: GenericArgs<'db>,
    tys: Vec<Ty<'db>>, offs: Vec<u32>, ops: Vec<Op<'db>>,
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
    let mut g = Gen { m, cx, ga, tys, offs, ops: vec![] };
    let mut starts = vec![];
    for b in &body.blocks {
        starts.push(g.ops.len() as u32);
        let done = b.stmts.iter().try_for_each(|s| g.stmt(s)).and_then(|()| g.term(&b.term));
        if let Err(e) = done { g.ops.push(Op::Trap(e)); }
    }
    let fix = |b: &mut u32| if *b != NONE { *b = starts[*b as usize] };
    for op in &mut g.ops {
        match op {
            Op::Jump(b) => fix(b),
            Op::Switch { cases, other, .. } => { cases.iter_mut().for_each(|c| fix(&mut c.1)); fix(other); }
            Op::Assert { unwind, .. } | Op::Panic { unwind, .. } => fix(unwind),
            Op::Call { next, unwind, .. } | Op::CallPtr { next, unwind, .. } | Op::DropAt { next, unwind, .. } => { fix(next); fix(unwind); }
            Op::CallDyn(d) => { fix(&mut d.next); fix(&mut d.unwind); }
            Op::Catch { next, .. } => fix(next),
            _ => {}
        }
    }
    let _ = inst;
    let args = (1..=body.args).map(|i| Ok((g.offs[i], cx.size(g.tys[i])?))).collect::<Res<_>>()?;
    let ret = cx.size(g.tys[0])?;
    Ok(Code { ops: g.ops, frame: at.next_multiple_of(16).max(16), align, args, ret, name })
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
                    Const::Static(s) => Val::C(self.m.constant(Inst::Static(*s))? as u128),
                    Const::Inline(o, e) => Val::M(self.m.constant(Inst::Inline(*o, *e, false, self.ga))?),
                    Const::Promoted(o, e) => Val::C(self.m.constant(Inst::Inline(*o, *e, true, self.ga))? as u128),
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
        let op = match &s.rv {
            Rvalue::Use(o) => { let (s, _) = self.val(o)?; Op::Copy { d, s, n: self.cx.size(dt)? } }
            Rvalue::Addr(p) => { let (p, t) = self.place(p)?; Op::Addr { d, p, fat: self.cx.tail(t).is_some() } }
            Rvalue::Bin(op, a, b) => { let ((a, t), (b, u)) = (self.val(a)?, self.val(b)?); Op::Bin { op: *op, t: self.num(t)?, u: self.num(u)?, d, a, b } }
            Rvalue::Checked(op, a, b) => { let ((a, t), (b, u)) = (self.val(a)?, self.val(b)?); Op::Checked { op: *op, t: self.num(t)?, u: self.num(u)?, flag: self.field_off(dt, None, 1)?, val: self.field_off(dt, None, 0)?, d, a, b } }
            Rvalue::BytesEq(a, b) => {
                let ((a, t), (b, _)) = (self.val(a)?, self.val(b)?);
                let len = match self.cx.deref_ty(t)?.kind() { TyKind::Array(_, n) => Some(self.cx.len(n)? as usize), _ => None };
                Op::BytesEq { d, a, b, len }
            }
            Rvalue::Un(op, a) => { let (a, t) = self.val(a)?; let mut n = self.num(t)?; if t.is_bool() { n.size = 0; } Op::Un { op: *op, t: n, d, a } }
            Rvalue::Cast(k, a) => { let (a, t) = self.val(a)?; return self.cast(*k, d, dt, a, t); }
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
                        CallableDefId::FunctionId(f) => match resolve(self.cx, f, ga)? { To::Inst(i) => i, _ => bail!("pointeur vers une fonction native") },
                        CallableDefId::StructId(s) => self.ctor(s.into(), from)?,
                        CallableDefId::EnumVariantId(v) => self.ctor(v.into(), from)?,
                    },
                    TyKind::Closure(..) => Inst::ClosurePtr(from),
                    k => bail!("pointeur de fonction depuis {k:?}"),
                };
                Op::Copy { d, s: Val::C(self.m.entry(e) as *const _ as usize as u128), n: 8 }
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
            Term::Assert { cond, expected, check, target, unwind } => { let a = self.val(cond)?.0; self.ops.push(Op::Assert { a, expected: *expected, check: *check, unwind: u(unwind) }); Op::Jump(*target) }
            Term::Return => Op::Return,
            Term::Resume => Op::Resume,
            Term::Unreachable => Op::Unreachable,
            Term::Drop { place, target, unwind } => {
                let (p, t) = self.place(place)?;
                if !self.cx.needs_drop(t) { Op::Jump(*target) } else {
                    let e = if matches!(t.kind(), TyKind::Dynamic(..)) { None } else { Some(self.m.entry(Inst::Drop(t))) };
                    Op::DropAt { e, p, next: *target, unwind: u(unwind) }
                }
            }
            Term::Call { func, args, dest, target, unwind } => {
                let (d, dt) = self.place(dest)?;
                let vals = args.iter().map(|a| self.val(a)).collect::<Res<Vec<_>>>()?;
                let tys: Vec<Ty<'db>> = vals.iter().map(|v| v.1).collect();
                let args: Box<[Val]> = vals.into_iter().map(|v| v.0).collect();
                let (next, unwind) = (*target, u(unwind));
                let to = match func {
                    Callee::Ptr(f) => { let f = self.val(f)?.0; self.ops.push(Op::CallPtr { f, args, d, next, unwind }); return Ok(()); }
                    Callee::Inst(i) => To::Inst(self.inst(i)),
                    Callee::Fn(f, ga) => { let ga = self.cx.subst(*ga, self.ga); match resolve(self.cx, *f, ga)? {
                        To::Dyn => {
                            let by_value = matches!(tys[0].kind(), TyKind::Dynamic(..));
                            self.ops.push(Op::CallDyn(Box::new(Dyn { f: *f, ga, args, by_value, d, next, unwind, seen: Default::default() })));
                            return Ok(());
                        }
                        t => t,
                    } }
                };
                match to {
                    To::Dyn => unreachable!(),
                    To::Panic(m) => Op::Panic { msg: m.into(), unwind },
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
                        Op::Call { e: self.m.entry(i), args, d, next, unwind }
                    }
                    To::Cleanup => {
                        let Some(f) = intrinsics::native(self.m, "__rust_panic_cleanup", ga_empty(), &tys, dt)? else { unreachable!() };
                        self.ops.push(Op::Native { f, args, d });
                        Op::Jump(next)
                    }
                    To::Native(f, ga) => {
                        let sig = FunctionSignature::of(self.cx.db, f);
                        let n = sig.name.as_str().to_owned();
                        match n.as_str() {
                            "catch_unwind" => { self.ops.push(Op::Catch { args, d, next }); return Ok(()); }
                            "const_eval_select" => {
                                let i = Inst::CallShim { self_ty: tys[2], args: tys[0], ret: dt, by_value: true };
                                self.ops.push(Op::Call { e: self.m.entry(i), args: Box::new([args[2].clone(), args[0].clone()]), d, next, unwind });
                                return Ok(());
                            }
                            _ => {}
                        }
                        match intrinsics::native(self.m, &n, ga, &tys, dt)? {
                            Some(f) => { self.ops.push(Op::Native { f, args, d }); Op::Jump(next) }
                            None if sig.has_body() => Op::Call { e: self.m.entry(Inst::Fn(f, ga)), args, d, next, unwind },
                            None => bail!("fonction native {n}"),
                        }
                    }
                }
            }
        };
        self.ops.push(op);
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
#[allow(unused)]
fn ga_empty<'db>() -> GenericArgs<'db> { GenericArgs::empty() }
