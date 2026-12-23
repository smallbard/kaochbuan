//! Layouts des types composés.
//!
//! rust-analyzer juge si le dernier champ peut perdre sa taille d'après l'instance concrète ;
//! rustc le juge d'après la définition générique, et l'ordre des champs en dépend
//! (`array::IntoIter`, `RefCell<T>`, `Mutex<T>`…). On refait donc ici le calcul des structures,
//! avec le même calculateur que rustc, et on délègue les types simples.
use std::cmp;

use hir_def::{AdtId, StructId, VariantId, attrs::AttrFlags, signatures::{StructFlags, StructSignature}};
use hir_ty::{layout::{Layout, RustcFieldIdx, RustcEnumVariantIdx}, next_solver::{GenericArgs, Ty, TyKind, infer::DbInternerInferExt, TypingMode}};
use rustc_abi::{Integer, LayoutCalculator, ReprOptions, StructKind, TargetDataLayout};
use rustc_index::IndexVec;
use rustc_type_ir::inherent::{GenericArgs as _, IntoKind};

use crate::{Res, bail, ty::Cx};

impl<'db> Cx<'db> {
    pub(crate) fn compute_layout(&self, t: Ty<'db>) -> Res<Layout> {
        let dl = self.db.target_data_layout_or_default(self.env.krate);
        let calc = LayoutCalculator::new(dl);
        let err = |e: &dyn std::fmt::Debug| format!("layout de {t:?} : {e:?}");
        Ok(match t.kind() {
            TyKind::Adt(a, args) => match a.def_id() {
                AdtId::StructId(s) if AttrFlags::repr(self.db, s.into()).unwrap_or_default().simd() => self.delegate(t)?,
                def => self.adt(def, args, dl, &calc)?,
            },
            TyKind::Tuple(ts) => {
                let fields = ts.iter().map(|t| self.layout(t)).collect::<Res<Vec<_>>>()?;
                let fields: IndexVec<RustcFieldIdx, _> = fields.iter().collect();
                let kind = if ts.is_empty() { StructKind::AlwaysSized } else { StructKind::MaybeUnsized };
                calc.univariant(&fields, &ReprOptions::default(), kind).map_err(|e| err(&e))?
            }
            TyKind::Array(e, n) => calc.array_like::<_, _, ()>(self.layout(e)?, Some(self.len(n)?)).map_err(|e| err(&e))?,
            TyKind::Slice(e) => calc.array_like::<_, _, ()>(self.layout(e)?, None).map_err(|e| err(&e))?,
            TyKind::Closure(_, a) => self.layout(self.norm(a.as_closure().tupled_upvars_ty()))?.clone(),
            _ => self.delegate(t)?,
        })
    }
    fn delegate(&self, t: Ty<'db>) -> Res<Layout> {
        self.db.layout_of_ty(t.store(), self.env.store()).map(|l| (*l).clone()).map_err(|e| format!("layout de {t:?} : {e:?}"))
    }

    fn adt(&self, def: AdtId, args: GenericArgs<'db>, dl: &TargetDataLayout, calc: &LayoutCalculator<&TargetDataLayout>) -> Res<Layout> {
        let fields = |v: VariantId| (0..self.field_count(v)).map(|i| self.layout(self.field_of(v, i, args))).collect::<Res<Vec<_>>>();
        let (attrs, variants) = match def {
            AdtId::StructId(s) => (AttrFlags::repr(self.db, s.into()), vec![fields(s.into())?]),
            AdtId::UnionId(u) => (AttrFlags::repr(self.db, u.into()), vec![fields(u.into())?]),
            AdtId::EnumId(e) => (AttrFlags::repr(self.db, e.into()), e.enum_variants(self.db).variants.values().map(|v| fields(v.0.into())).collect::<Res<_>>()?),
        };
        let repr = attrs.unwrap_or_default();
        let variants: IndexVec<RustcEnumVariantIdx, IndexVec<RustcFieldIdx, _>> = variants.iter().map(|v: &Vec<&Layout>| v.iter().collect()).collect();
        let err = |e: &dyn std::fmt::Debug| format!("layout de {def:?} : {e:?}");
        if let AdtId::UnionId(_) = def { return calc.layout_of_union(&repr, &variants).map_err(|e| err(&e)); }
        let (no_niche, sized) = match def {
            AdtId::StructId(s) => (StructSignature::of(self.db, s).flags.intersects(StructFlags::IS_UNSAFE_CELL | StructFlags::IS_UNSAFE_PINNED), self.always_sized(s)),
            _ => (false, false),
        };
        let discrs = match def {
            AdtId::EnumId(e) => e.enum_variants(self.db).variants.values().enumerate()
                .map(|(i, v)| self.db.const_eval_discriminant(v.0).map(|d| (RustcEnumVariantIdx(i), d)).map_err(|e| err(&e))).collect::<Res<Vec<_>>>()?,
            _ => vec![],
        };
        if let Some(i) = repr.int {
            let i = Integer::from_attr(dl, i);
            if discrs.iter().any(|(_, d)| cmp::min(Integer::fit_unsigned(*d as u128), Integer::fit_signed(*d)) > i) { bail!("discriminant trop grand pour {def:?}"); }
        }
        calc.layout_of_struct_or_enum(&repr, &variants, matches!(def, AdtId::EnumId(_)), no_niche, |min, max| discr_type(dl, &repr, min, max), discrs.into_iter(), sized).map_err(|e| err(&e))
    }

    /// Le dernier champ garde-t-il une taille connue quels que soient les paramètres ?
    fn always_sized(&self, s: StructId) -> bool {
        let v = s.into();
        let n = self.field_count(v);
        if n == 0 { return true; }
        let infcx = self.it().infer_ctxt().build(TypingMode::non_body_analysis());
        let last = self.db.field_types(v).iter().last().map(|f| f.1.ty().instantiate_identity().skip_norm_wip());
        last.is_none_or(|t| infcx.type_is_sized_modulo_regions(self.db.trait_environment(s.into()), t))
    }
}

fn discr_type(dl: &TargetDataLayout, repr: &ReprOptions, min: i128, max: i128) -> (Integer, bool) {
    if let Some(i) = repr.int { return (Integer::from_attr(dl, i), i.is_signed()); }
    let unsigned = Integer::fit_unsigned(cmp::max(min as u128, max as u128));
    let signed = cmp::max(Integer::fit_signed(min), Integer::fit_signed(max));
    let least = if repr.c() { dl.c_enum_min_size } else { Integer::I8 };
    if unsigned <= signed { (cmp::max(unsigned, least), false) } else { (cmp::max(signed, least), true) }
}
