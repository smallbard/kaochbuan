//! Access to rust-analyzer's types: substitution, normalization, projections, layouts.
use std::{cell::RefCell, collections::HashMap, ops::ControlFlow, rc::Rc};

use hir_def::{
    AdtId, HasModule, LocalFieldId, VariantId,
    signatures::{StructFlags, StructSignature},
};
use hir_ty::{
    ParamEnvAndCrate,
    consteval::try_const_usize,
    db::{DropGlue, HirDatabase, InternedCoroutineId},
    layout::Layout,
    next_solver::{
        Const, ConstKind, DbInterner, GenericArgs, ParamEnv, Region, Ty, TyKind, TypingEnv, TypingMode,
        infer::{DbInternerInferExt, InferCtxt, traits::ObligationCause},
        obligation_ctxt::ObligationCtxt,
    },
};
use la_arena::RawIdx;
use rustc_type_ir::{
    Interner, TypeFlags, TypeFoldable, TypeFolder, TypeSuperFoldable, TypeSuperVisitable, TypeVisitable,
    TypeVisitableExt, TypeVisitor,
    inherent::{GenericArgs as _, IntoKind},
};

use crate::{
    Res, bail,
    il::{Proj, coroutine::Coroutine},
};

/// Typing environment: generic during translation, empty during execution.
pub struct Cx<'db> {
    pub db: &'db dyn HirDatabase,
    pub infcx: InferCtxt<'db>,
    pub env: ParamEnvAndCrate<'db>,
    mode: TypingMode<'db>,
    pub layouts: RefCell<HashMap<Ty<'db>, &'db Layout>>,
    glue: RefCell<HashMap<Ty<'db>, bool>>,
    /// Translated `async` bodies: the layout of a future depends on them.
    pub coroutines: RefCell<HashMap<(InternedCoroutineId<'db>, bool), Res<Rc<Coroutine<'db>>>>>,
    /// Concrete types of the fields of each future.
    pub futures: RefCell<HashMap<Ty<'db>, Rc<[Ty<'db>]>>>,
    /// See `depend`.
    pub rec: crate::reload::depend::Recorder<'db>,
}

struct Subst<'a, 'db> {
    cx: &'a Cx<'db>,
    args: Option<GenericArgs<'db>>,
}

impl<'db> TypeFolder<DbInterner<'db>> for Subst<'_, 'db> {
    fn cx(&self) -> DbInterner<'db> {
        self.cx.infcx.interner
    }
    fn fold_ty(&mut self, ty: Ty<'db>) -> Ty<'db> {
        if !ty.has_type_flags(TypeFlags::HAS_ALIAS | TypeFlags::HAS_PARAM) {
            return ty;
        }
        match ty.kind() {
            TyKind::Alias(..) => {
                let ty = ty.super_fold_with(self);
                // Under a `for<'a>`, the type depends on a bound variable: it will be normalized once instantiated.
                if ty.has_escaping_bound_vars() {
                    return ty;
                }
                if self.cx.rec.on.get() {
                    self.cx.note_alias(ty);
                }
                if let Some((f, t)) = self.cx.trait_opaque(ty) {
                    // No implementation to look at yet: the type stays hidden, it will be resolved at run time.
                    if !matches!(self.cx.mode, TypingMode::PostAnalysis)
                        || ty.has_type_flags(TypeFlags::HAS_PARAM | TypeFlags::HAS_INFER)
                    {
                        return ty;
                    }
                    if let Some(t) = self.cx.implemented_opaque(ty, f, t) {
                        return t.fold_with(self);
                    }
                } else if let Some(t) = self.cx.hidden(ty) {
                    return t.fold_with(self);
                }
                let mut ocx = ObligationCtxt::new(&self.cx.infcx);
                match ocx.structurally_normalize_ty(&ObligationCause::dummy(), self.cx.env.param_env, ty) {
                    Ok(n) => {
                        let n = self.cx.infcx.resolve_vars_if_possible(n);
                        // A different opaque type is a real result: the future of `x.await` is `x` itself.
                        let stuck = match n.kind() {
                            TyKind::Alias(a) => !matches!(a.kind, rustc_type_ir::AliasTyKind::Opaque { .. }),
                            TyKind::Infer(_) => true,
                            _ => false,
                        };
                        if n == ty || stuck { self.cx.inherited_ty(ty).unwrap_or(ty) } else { n.fold_with(self) }
                    }
                    Err(_) => self.cx.inherited_ty(ty).unwrap_or(ty),
                }
            }
            TyKind::Param(p) => match self.args {
                Some(a) => a.as_slice().get(p.index as usize).and_then(|a| a.ty()).unwrap_or(ty),
                None => ty,
            },
            _ => ty.super_fold_with(self),
        }
    }
    fn fold_const(&mut self, c: Const<'db>) -> Const<'db> {
        match (c.kind(), self.args) {
            (ConstKind::Param(p), Some(a)) => a.as_slice().get(p.index as usize).and_then(|a| a.konst()).unwrap_or(c),
            _ => c.super_fold_with(self),
        }
    }
    /// Left in place, a lifetime parameter would make the type look generic.
    fn fold_region(&mut self, r: Region<'db>) -> Region<'db> {
        match (r.kind(), self.args) {
            (rustc_type_ir::RegionKind::ReEarlyParam(p), Some(a)) => a
                .as_slice()
                .get(p.index as usize)
                .and_then(|a| a.region())
                .unwrap_or_else(|| Region::new_erased(self.cx.infcx.interner)),
            _ => r,
        }
    }
}

impl<'db> Cx<'db> {
    pub fn new(db: &'db dyn HirDatabase, env: ParamEnvAndCrate<'db>, body: bool) -> Self {
        let mode = if body { TypingMode::non_body_analysis() } else { TypingMode::PostAnalysis };
        let infcx = DbInterner::new_with(db, env.krate).infer_ctxt().build(mode);
        Cx {
            db,
            infcx,
            env,
            mode,
            layouts: Default::default(),
            glue: Default::default(),
            coroutines: Default::default(),
            futures: Default::default(),
            rec: Default::default(),
        }
    }
    /// To be called after a modification of the sources: forgets what may have been derived from the old ones.
    pub fn refresh(&self) {
        self.glue.borrow_mut().clear();
        self.renew();
    }
    /// The solver keeps a cache per thread, cleared only when an interner is created: to be done in each
    /// thread after a modification.
    pub fn renew(&self) {
        let _ = DbInterner::new_with(self.db, self.env.krate);
    }
    pub fn it(&self) -> DbInterner<'db> {
        self.infcx.interner
    }
    pub fn env_empty(krate: base_db_crate::Crate) -> ParamEnvAndCrate<'db> {
        ParamEnvAndCrate { param_env: ParamEnv::empty(), krate }
    }

    /// Replaces the generic parameters and resolves the associated types.
    pub fn subst<T: TypeFoldable<DbInterner<'db>>>(&self, v: T, args: GenericArgs<'db>) -> T {
        v.fold_with(&mut Subst { cx: self, args: Some(args) })
    }
    pub fn norm<T: TypeFoldable<DbInterner<'db>>>(&self, v: T) -> T {
        v.fold_with(&mut Subst { cx: self, args: None })
    }

    /// This type depends on the implementations of a trait, or on the body of a function.
    fn note_alias(&self, ty: Ty<'db>) {
        use hir_def::{ItemContainerId, Lookup};
        let TyKind::Alias(a) = ty.kind() else { return };
        match a.kind {
            rustc_type_ir::AliasTyKind::Projection { def_id } => {
                if let ItemContainerId::TraitId(t) = def_id.0.lookup(self.db).container {
                    self.rec.push(|| crate::reload::depend::Raw::Trait(t));
                }
            }
            rustc_type_ir::AliasTyKind::Opaque { def_id } => {
                if let hir_ty::ImplTraitId::ReturnTypeImplTrait(f, _) = def_id.0.loc(self.db) {
                    self.rec.push(|| crate::reload::depend::Raw::Hidden(f));
                }
            }
            _ => {}
        }
    }
    pub fn is_copy(&self, t: Ty<'db>) -> bool {
        match t.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(..)
            | TyKind::Never => true,
            TyKind::Ref(_, _, m) => m.is_not(),
            _ => self.infcx.type_is_copy_modulo_regions(self.env.param_env, t),
        }
    }
    /// True if the value may need a drop.
    pub fn needs_drop(&self, t: Ty<'db>) -> bool {
        if t.is_scalar() || matches!(t.kind(), TyKind::Ref(..) | TyKind::Str | TyKind::Never | TyKind::FnDef(..)) {
            return false;
        }
        if let Some(r) = self.glue.borrow().get(&t) {
            return *r;
        }
        let r = match t.kind() {
            TyKind::Dynamic(..) => true,
            TyKind::Closure(_, a) => a.as_closure().upvar_tys().iter().any(|t| self.needs_drop(t)),
            TyKind::CoroutineClosure(_, a) => a.as_coroutine_closure().upvar_tys().iter().any(|t| self.needs_drop(t)),
            // In a generic body, it is not known yet what a future keeps.
            TyKind::Coroutine(..) => {
                !matches!(self.mode, TypingMode::PostAnalysis)
                    || self.future(t).is_ok_and(|f| f.iter().any(|t| self.needs_drop(*t)))
            }
            TyKind::Tuple(ts) => ts.iter().any(|t| self.needs_drop(t)),
            TyKind::Array(e, _) | TyKind::Slice(e) => self.needs_drop(e),
            // Even if rust-analyzer did not understand its arguments: skipping it would make the program wrong in silence.
            TyKind::Adt(a, _) if self.db.destructor(a.def_id()).is_some() => true,
            _ => {
                let env = TypingEnv { typing_mode: self.mode, krate: self.env.krate, param_env: self.env.param_env };
                self.db.has_drop_glue(t, env) != DropGlue::None || self.hides_future(t)
            }
        };
        self.glue.borrow_mut().insert(t, r);
        r
    }
    /// rust-analyzer only looks at the captures of a future: here, everything it can keep counts.
    fn hides_future(&self, t: Ty<'db>) -> bool {
        let TyKind::Adt(a, args) = t.kind() else { return false };
        if !args.iter().any(|a| a.ty().is_some_and(has_future)) {
            return false;
        }
        let flags = |s| {
            StructSignature::of(self.db, s)
                .flags
                .intersects(StructFlags::IS_MANUALLY_DROP | StructFlags::IS_PHANTOM_DATA)
        };
        // A recursive type goes through a pointer, whose type has its own drop.
        let any = |v: VariantId| (0..self.field_count(v)).any(|i| self.needs_drop(self.field_of(v, i, args)));
        match a.def_id() {
            AdtId::StructId(s) => !flags(s) && any(s.into()),
            AdtId::UnionId(_) => false,
            AdtId::EnumId(e) => e.enum_variants(self.db).variants.values().any(|v| any(v.0.into())),
        }
    }
    /// Translated `async` body, and kept.
    pub fn coroutine(&self, id: InternedCoroutineId<'db>, by_move: bool) -> Res<Rc<Coroutine<'db>>> {
        let k = (id, by_move);
        if let Some(c) = self.coroutines.borrow().get(&k) {
            return c.clone();
        }
        let c = crate::il::lower::coroutine(self.db, id, by_move).map(Rc::new);
        self.coroutines.borrow_mut().insert(k, c.clone());
        c
    }
    /// Types of the fields of a concrete future.
    pub fn future(&self, t: Ty<'db>) -> Res<Rc<[Ty<'db>]>> {
        if let Some(f) = self.futures.borrow().get(&t) {
            return Ok(f.clone());
        }
        let Some((id, by_move, args)) = crate::il::coroutine::of(t) else { bail!("future expected, not {t:?}") };
        let f: Rc<[Ty<'db>]> = self.coroutine(id, by_move)?.fields.iter().map(|f| self.subst(*f, args)).collect();
        self.futures.borrow_mut().insert(t, f.clone());
        Ok(f)
    }
    pub fn mk_ref(&self, t: Ty<'db>) -> Ty<'db> {
        Ty::new_imm_ref(self.it(), Region::new_erased(self.it()), t)
    }
    pub fn mk_ptr(&self, t: Ty<'db>) -> Ty<'db> {
        Ty::new_imm_ptr(self.it(), t)
    }
    pub fn mk_tuple(&self, t: &[Ty<'db>]) -> Ty<'db> {
        rustc_type_ir::inherent::Ty::new_tup(self.it(), t)
    }
    pub fn unit(&self) -> Ty<'db> {
        Ty::new_empty_tuple(self.it())
    }
    pub fn len(&self, c: Const<'db>) -> Res<u64> {
        try_const_usize(self.db, c).map(|x| x as u64).ok_or_else(|| format!("unknown array length: {c:?}"))
    }

    pub fn variant(&self, adt: AdtId, v: Option<u32>) -> Res<VariantId> {
        Ok(match (adt, v) {
            (AdtId::StructId(s), _) => s.into(),
            (AdtId::UnionId(u), _) => u.into(),
            (AdtId::EnumId(e), Some(v)) => e.enum_variants(self.db).variants[v as usize].0.into(),
            (AdtId::EnumId(_), None) => bail!("field of an enum without a variant"),
        })
    }
    pub fn field_count(&self, v: VariantId) -> u32 {
        v.fields(self.db).fields().len() as u32
    }
    pub fn field_of(&self, v: VariantId, i: u32, args: GenericArgs<'db>) -> Ty<'db> {
        let t = self.db.field_types(v)[LocalFieldId::from_raw(RawIdx::from_u32(i))].ty();
        self.norm(t.instantiate(self.it(), args).skip_norm_wip())
    }
    pub fn field_ty(&self, t: Ty<'db>, v: Option<u32>, i: u32) -> Res<Ty<'db>> {
        Ok(match t.kind() {
            TyKind::Adt(a, args) => self.field_of(self.variant(a.def_id(), v)?, i, args),
            TyKind::Tuple(ts) => ts.as_slice()[i as usize],
            TyKind::Closure(_, a) => self.norm(a.as_closure().upvar_tys().as_slice()[i as usize]),
            TyKind::CoroutineClosure(_, a) => self.norm(a.as_coroutine_closure().upvar_tys().as_slice()[i as usize]),
            TyKind::Coroutine(..) => self.future(t)?[i as usize],
            k => bail!("field {i} of {k:?}"),
        })
    }
    pub fn deref_ty(&self, t: Ty<'db>) -> Res<Ty<'db>> {
        match t.builtin_deref(true) {
            Some(t) => Ok(self.norm(t)),
            None => bail!("dereference of {t:?}"),
        }
    }
    pub fn proj_ty(&self, t: Ty<'db>, p: &Proj) -> Res<Ty<'db>> {
        let t = self.norm(t);
        Ok(match p {
            Proj::Deref => self.deref_ty(t)?,
            Proj::Field(v, i) => self.field_ty(t, *v, *i)?,
            Proj::Index(_) | Proj::ConstIndex { .. } => match t.builtin_index() {
                Some(t) => self.norm(t),
                None => bail!("index into {t:?}"),
            },
            Proj::Subslice { from, to } => match t.kind() {
                TyKind::Array(e, n) => Ty::new_array(self.it(), e, self.len(n)? - from - to),
                _ => t,
            },
        })
    }

    pub fn layout(&self, t: Ty<'db>) -> Res<&'db Layout> {
        if let Some(l) = self.layouts.borrow().get(&t) {
            return Ok(l);
        }
        // The layouts live as long as the machine: they are kept for good.
        let l: &'db Layout = Box::leak(Box::new(self.compute_layout(t)?));
        self.layouts.borrow_mut().insert(t, l);
        Ok(l)
    }
    pub fn size(&self, t: Ty<'db>) -> Res<usize> {
        Ok(self.layout(t)?.size.bytes_usize())
    }
    /// Last unsized field: `str`, `[T]` or `dyn Trait`, otherwise `None`.
    pub fn tail(&self, t: Ty<'db>) -> Option<Ty<'db>> {
        match t.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(..) => Some(t),
            TyKind::Adt(a, args) => match a.def_id() {
                AdtId::StructId(s) => {
                    let n = self.field_count(s.into());
                    if n == 0 { None } else { self.tail(self.field_of(s.into(), n - 1, args)) }
                }
                _ => None,
            },
            TyKind::Tuple(ts) => ts.as_slice().last().and_then(|t| self.tail(*t)),
            _ => None,
        }
    }
    pub fn krate_of(&self, m: impl HasModule) -> base_db_crate::Crate {
        m.krate(self.db)
    }
}

/// What, in `found`, is in the place of this `impl Trait` in `wanted`.
fn same_place<'db>(
    wanted: Ty<'db>,
    found: Ty<'db>,
    id: hir_ty::next_solver::OpaqueTyIdWrapper<'db>,
) -> Option<Ty<'db>> {
    let all = |a: GenericArgs<'db>, b: GenericArgs<'db>| {
        a.iter().zip(b.iter()).find_map(|(a, b)| same_place(a.ty()?, b.ty()?, id))
    };
    match (wanted.kind(), found.kind()) {
        (TyKind::Alias(a), _) if matches!(a.kind, rustc_type_ir::AliasTyKind::Opaque { def_id } if def_id == id) => {
            Some(found)
        }
        (TyKind::Adt(a, x), TyKind::Adt(b, y)) if a == b => all(x, y),
        (TyKind::Ref(_, a, _), TyKind::Ref(_, b, _))
        | (TyKind::RawPtr(a, _), TyKind::RawPtr(b, _))
        | (TyKind::Slice(a), TyKind::Slice(b))
        | (TyKind::Array(a, _), TyKind::Array(b, _)) => same_place(a, b, id),
        (TyKind::Tuple(a), TyKind::Tuple(b)) => a.iter().zip(b.iter()).find_map(|(a, b)| same_place(a, b, id)),
        _ => None,
    }
}

/// True if this type names a future.
pub fn has_future(t: Ty<'_>) -> bool {
    struct Find;
    impl<'db> TypeVisitor<DbInterner<'db>> for Find {
        type Result = ControlFlow<()>;
        fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
            if matches!(t.kind(), TyKind::Coroutine(..)) { ControlFlow::Break(()) } else { t.super_visit_with(self) }
        }
    }
    t.visit_with(&mut Find).is_break()
}

/// `base_db` is named only here.
pub mod base_db_crate {
    pub use base_db::Crate;
}

pub fn name(s: &str) -> hir_expand::name::Name {
    hir_expand::name::Name::new_root(s)
}

/// Replaces the lifetimes of an open `for<'a>` by an erased lifetime.
struct Unbind<'db> {
    it: DbInterner<'db>,
    depth: rustc_type_ir::DebruijnIndex,
}
impl<'db> TypeFolder<DbInterner<'db>> for Unbind<'db> {
    fn cx(&self) -> DbInterner<'db> {
        self.it
    }
    fn fold_binder<T: TypeFoldable<DbInterner<'db>>>(
        &mut self,
        t: rustc_type_ir::Binder<DbInterner<'db>, T>,
    ) -> rustc_type_ir::Binder<DbInterner<'db>, T> {
        self.depth.shift_in(1);
        let t = t.super_fold_with(self);
        self.depth.shift_out(1);
        t
    }
    fn fold_region(&mut self, r: Region<'db>) -> Region<'db> {
        match r.kind() {
            rustc_type_ir::RegionKind::ReBound(rustc_type_ir::BoundVarIndexKind::Bound(d), _) if d >= self.depth => {
                Region::new_erased(self.it)
            }
            _ => r,
        }
    }
}

impl<'db> Cx<'db> {
    /// Content of a `for<'a> …`, normalized, without bound variables.
    pub fn open<T: TypeFoldable<DbInterner<'db>>>(&self, b: rustc_type_ir::Binder<DbInterner<'db>, T>) -> T {
        self.norm(b.skip_binder().fold_with(&mut Unbind { it: self.it(), depth: rustc_type_ir::INNERMOST }))
    }

    /// Specialization: when the chosen implementation does not redefine `f`, the one it
    /// specializes provides it, before the default body of the trait.
    pub fn parent_impl(
        &self,
        t: hir_def::TraitId,
        f: hir_def::FunctionId,
        ga: GenericArgs<'db>,
    ) -> Option<(hir_def::FunctionId, GenericArgs<'db>)> {
        let db = self.db;
        match self.parent_item(t, &hir_def::signatures::FunctionSignature::of(db, f).name, ga)? {
            (hir_def::AssocItemId::FunctionId(g), a) => Some((g, a)),
            _ => None,
        }
    }

    /// Trait method of which this type is the `impl Trait`, or the future if it is `async`.
    fn trait_opaque(&self, ty: Ty<'db>) -> Option<(hir_def::FunctionId, hir_def::TraitId)> {
        use hir_def::{ItemContainerId, Lookup};
        let TyKind::Alias(a) = ty.kind() else { return None };
        let rustc_type_ir::AliasTyKind::Opaque { def_id } = a.kind else { return None };
        let hir_ty::ImplTraitId::ReturnTypeImplTrait(f, _) = def_id.0.loc(self.db) else { return None };
        let ItemContainerId::TraitId(t) = f.lookup(self.db).container else { return None };
        Some((f, t))
    }
    /// Type hidden by an `impl Trait` of a function, one step only: rust-analyzer would go on up to the futures of trait
    /// methods, for which it does not look for the implementation.
    fn hidden(&self, ty: Ty<'db>) -> Option<Ty<'db>> {
        if !matches!(self.mode, TypingMode::PostAnalysis)
            || ty.has_type_flags(TypeFlags::HAS_PARAM | TypeFlags::HAS_INFER)
        {
            return None;
        }
        let TyKind::Alias(a) = ty.kind() else { return None };
        let rustc_type_ir::AliasTyKind::Opaque { def_id } = a.kind else { return None };
        let t = self.it().type_of(def_id.into()).instantiate(self.it(), a.args).skip_norm_wip();
        (t != ty && !t.has_type_flags(TypeFlags::HAS_ERROR)).then_some(t)
    }
    /// Its concrete type comes from the implementation, while rust-analyzer looks at the default body, which may
    /// not exist.
    fn implemented_opaque(&self, ty: Ty<'db>, f: hir_def::FunctionId, t: hir_def::TraitId) -> Option<Ty<'db>> {
        use hir_def::CallableDefId;
        let TyKind::Alias(a) = ty.kind() else { return None };
        let rustc_type_ir::AliasTyKind::Opaque { def_id } = a.kind else { return None };
        let (either::Either::Left(g), args) = self.db.lookup_impl_method(self.env, f, a.args) else { return None };
        let (g, args) = if g == f { self.parent_impl(t, f, a.args)? } else { (g, args) };
        if g == f {
            return None;
        }
        let out = |f, args| {
            self.db
                .callable_item_signature(CallableDefId::FunctionId(f))
                .instantiate(self.it(), args)
                .skip_norm_wip()
                .skip_binder()
                .output()
        };
        same_place(out(f, a.args), out(g, args), def_id)
    }

    /// Same lookup for an associated type, which rust-analyzer leaves unresolved in this case.
    fn inherited_ty(&self, ty: Ty<'db>) -> Option<Ty<'db>> {
        use hir_def::{ItemContainerId, Lookup, signatures::TypeAliasSignature};
        if ty.has_type_flags(TypeFlags::HAS_PARAM | TypeFlags::HAS_INFER) {
            return None;
        }
        let TyKind::Alias(a) = ty.kind() else { return None };
        let rustc_type_ir::AliasTyKind::Projection { def_id } = a.kind else { return None };
        let ItemContainerId::TraitId(t) = def_id.0.lookup(self.db).container else { return None };
        let (hir_def::AssocItemId::TypeAliasId(g), args) =
            self.parent_item(t, &TypeAliasSignature::of(self.db, def_id.0).name, a.args)?
        else {
            return None;
        };
        Some(self.subst(self.db.ty(g.into()).instantiate_identity().skip_norm_wip(), args))
    }

    fn parent_item(
        &self,
        t: hir_def::TraitId,
        name: &hir_expand::name::Name,
        ga: GenericArgs<'db>,
    ) -> Option<(hir_def::AssocItemId, GenericArgs<'db>)> {
        use hir_ty::{
            GenericPredicates, Span,
            method_resolution::TraitImpls,
            next_solver::{TraitRef, util::clauses_as_obligations},
        };
        let db = self.db;
        let n = hir_def::hir::generics::GenericParams::of(db, t.into()).len();
        let mut krates = vec![t.krate(db)];
        if let Some((a, _)) = ga.as_slice()[0].ty().and_then(|t| t.as_adt()) {
            let k = a.krate(db);
            if !krates.contains(&k) {
                krates.push(k);
            }
        }
        let mut found = vec![];
        for k in krates {
            let impls = TraitImpls::for_crate(db, k);
            impls.for_trait(t, |x| {
                if let either::Either::Left(ids) = x {
                    found.extend(ids.iter().filter_map(|i| {
                        i.impl_items(db).items.iter().find_map(|(m, it)| (m == name).then_some((*i, *it)))
                    }));
                }
            });
        }
        let want = TraitRef::new_from_args(self.it(), t.into(), GenericArgs::new_from_slice(&ga.as_slice()[..n]));
        let cause = ObligationCause::dummy();
        let fits: Vec<_> = found
            .into_iter()
            .filter_map(|(i, g)| {
                let infcx = self.it().infer_ctxt().build(TypingMode::PostAnalysis);
                let args = infcx.fresh_args_for_item(Span::Dummy, i.into());
                let have = db.impl_trait(i)?.instantiate(self.it(), args).skip_norm_wip();
                let mut ocx = ObligationCtxt::new(&infcx);
                ocx.eq(&cause, self.env.param_env, want, have).ok()?;
                ocx.register_obligations(clauses_as_obligations(
                    GenericPredicates::query_all(db, i.into())
                        .iter_instantiated(self.it(), args.as_slice())
                        .map(|c| c.skip_norm_wip()),
                    cause,
                    self.env.param_env,
                ));
                if !ocx.evaluate_obligations_error_on_ambiguity().is_empty() {
                    return None;
                }
                let args = infcx.resolve_vars_if_possible(args);
                Some((i, g, args.fold_with(&mut NoInfer(self.it()))))
            })
            .collect();
        let (_, g, args) = fits.iter().find(|p| !fits.iter().any(|q| q.0 != p.0 && db.specializes(q.0, p.0)))?;
        Some((*g, self.norm(GenericArgs::new_from_iter(args.iter().chain(ga.iter().skip(n))))))
    }
}

/// Erases the lifetimes that remained unknown after looking up an implementation.
struct NoInfer<'db>(DbInterner<'db>);
impl<'db> TypeFolder<DbInterner<'db>> for NoInfer<'db> {
    fn cx(&self) -> DbInterner<'db> {
        self.0
    }
    fn fold_region(&mut self, r: Region<'db>) -> Region<'db> {
        if matches!(r.kind(), rustc_type_ir::RegionKind::ReVar(_)) { Region::new_erased(self.0) } else { r }
    }
}

/// Erases all lifetimes, to compare two types.
struct Erase<'db>(DbInterner<'db>);
impl<'db> TypeFolder<DbInterner<'db>> for Erase<'db> {
    fn cx(&self) -> DbInterner<'db> {
        self.0
    }
    fn fold_region(&mut self, _: Region<'db>) -> Region<'db> {
        Region::new_erased(self.0)
    }
}
/// Keeps what tells two types apart for `TypeId`: the lifetimes bound by a `for<'a>`, without their names.
struct Identity<'db>(DbInterner<'db>);
impl<'db> TypeFolder<DbInterner<'db>> for Identity<'db> {
    fn cx(&self) -> DbInterner<'db> {
        self.0
    }
    fn fold_binder<T: TypeFoldable<DbInterner<'db>>>(
        &mut self,
        b: rustc_type_ir::Binder<DbInterner<'db>, T>,
    ) -> rustc_type_ir::Binder<DbInterner<'db>, T> {
        use rustc_type_ir::{Interner, TypeSuperFoldable};
        self.0.anonymize_bound_vars(b).super_fold_with(self)
    }
    fn fold_region(&mut self, r: Region<'db>) -> Region<'db> {
        if matches!(r.kind(), rustc_type_ir::RegionKind::ReBound(..)) { r } else { Region::new_erased(self.0) }
    }
}
impl<'db> Cx<'db> {
    pub fn erase(&self, t: Ty<'db>) -> Ty<'db> {
        t.fold_with(&mut Erase(self.it()))
    }
    /// Generic arguments of a function that only has lifetimes, erased.
    pub fn only_lifetimes(&self, f: hir_def::FunctionId) -> Option<GenericArgs<'db>> {
        let args =
            <GenericArgs<'db> as rustc_type_ir::inherent::GenericArgs<_>>::identity_for_item(self.it(), f.into());
        args.iter()
            .all(|a| matches!(a.kind(), rustc_type_ir::GenericArgKind::Lifetime(_)))
            .then(|| args.fold_with(&mut Erase(self.it())))
    }
    /// The same type for each writing of what `TypeId` sees as equal.
    pub fn identity(&self, t: Ty<'db>) -> Ty<'db> {
        t.fold_with(&mut Identity(self.it()))
    }
}

impl<'db> Cx<'db> {
    /// `dyn PanicPayload`, read in the signature of `std::panicking::rust_panic`.
    pub fn panic_payload(&self) -> Option<Ty<'db>> {
        let f = crate::front::find::function(self.db, base_db::LangCrateOrigin::Std, &["panicking", "rust_panic"])?;
        let sig = self.open(
            self.db
                .callable_item_signature(hir_def::CallableDefId::FunctionId(f))
                .instantiate_identity()
                .skip_norm_wip(),
        );
        match sig.inputs()[0].kind() {
            TyKind::Ref(_, t, _) => Some(t),
            _ => None,
        }
    }
}
