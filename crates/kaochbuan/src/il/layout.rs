//! Layouts of composite types.
//!
//! rust-analyzer judges whether the last field can be unsized from the concrete instance;
//! rustc judges it from the generic definition, and the order of the fields depends on it
//! (`array::IntoIter`, `RefCell<T>`, `Mutex<T>`…). The computation of structs is therefore redone here,
//! with the same calculator as rustc, and simple types are delegated.
use std::cmp;

use hir_def::{
    AdtId, StructId, VariantId,
    attrs::AttrFlags,
    signatures::{StructFlags, StructSignature},
};
use hir_ty::{
    layout::{Layout, RustcEnumVariantIdx, RustcFieldIdx},
    next_solver::{GenericArgs, Ty, TyKind, TypingMode, infer::DbInternerInferExt},
};
use rustc_abi::{
    AbiAlign, Align, FieldsShape, Integer, LayoutCalculator, ReprOptions, Size, StructKind, TargetDataLayout,
};
use rustc_index::IndexVec;
use rustc_type_ir::inherent::{GenericArgs as _, IntoKind};

use crate::{Res, bail, il::ty::Cx};

impl<'db> Cx<'db> {
    pub fn owner_name(&self, o: hir_ty::InferBodyId<'db>) -> String {
        match o.as_function() {
            Some(f) => hir_def::signatures::FunctionSignature::of(self.db, f).name.as_str().to_owned(),
            None => match o {
                hir_ty::InferBodyId::DefWithBodyId(hir_def::DefWithBodyId::ConstId(c)) => {
                    let sig = hir_def::signatures::ConstSignature::of(self.db, c);
                    format!("constant {}", sig.name.as_ref().map_or("_", |n| n.as_str()))
                }
                hir_ty::InferBodyId::DefWithBodyId(hir_def::DefWithBodyId::StaticId(s)) => {
                    format!("static {}", hir_def::signatures::StaticSignature::of(self.db, s).name.as_str())
                }
                hir_ty::InferBodyId::AnonConstId(c) => format!("{{constant}} of {:?}", c.loc(self.db).owner),
                _ => "{constant}".into(),
            },
        }
    }
    pub(crate) fn compute_layout(&self, t: Ty<'db>) -> Res<Layout> {
        let dl = self.db.target_data_layout_or_default(self.env.krate);
        let calc = LayoutCalculator::new(dl);
        let err = |e: &dyn std::fmt::Debug| format!("layout of {t:?}: {e:?}");
        Ok(match t.kind() {
            TyKind::Adt(a, args) => match a.def_id() {
                AdtId::StructId(s) if AttrFlags::repr(self.db, s.into()).unwrap_or_default().simd() => {
                    self.delegate(t)?
                }
                def => self.adt(def, args, dl, &calc)?,
            },
            TyKind::Tuple(ts) => {
                let fields = ts.iter().map(|t| self.layout(t)).collect::<Res<Vec<_>>>()?;
                let fields: IndexVec<RustcFieldIdx, _> = fields.iter().collect();
                let kind = if ts.is_empty() { StructKind::AlwaysSized } else { StructKind::MaybeUnsized };
                calc.univariant(&fields, &ReprOptions::default(), kind).map_err(|e| err(&e))?
            }
            TyKind::Array(e, n) => {
                calc.array_like::<_, _, ()>(self.layout(e)?, Some(self.len(n)?)).map_err(|e| err(&e))?
            }
            TyKind::Slice(e) => calc.array_like::<_, _, ()>(self.layout(e)?, None).map_err(|e| err(&e))?,
            TyKind::Closure(_, a) => self.layout(self.norm(a.as_closure().tupled_upvars_ty()))?.clone(),
            TyKind::CoroutineClosure(_, a) => {
                self.layout(self.norm(a.as_coroutine_closure().tupled_upvars_ty()))?.clone()
            }
            TyKind::Coroutine(..) => self.future_layout(t)?,
            _ => self.delegate(t)?,
        })
    }
    /// Puts each field at the first free place: two fields that are never used at the same time may
    /// overlap. The largest first: those are the futures awaited one after the other.
    fn future_layout(&self, t: Ty<'db>) -> Res<Layout> {
        let Some((id, by_move, _)) = crate::il::coroutine::of(t) else { bail!("future expected") };
        let c = self.coroutine(id, by_move)?;
        let fields = self.future(t)?;
        let parts = fields
            .iter()
            .zip(&c.fields)
            .map(|(t, declared)| {
                // The type before substitution of the parameters tells where a field that cannot be placed comes from.
                let l = self.layout(*t).map_err(|e| {
                    if e.len() > 1500 {
                        e
                    } else {
                        format!("{e} < field {declared:?} of {}", self.owner_name(id.loc(self.db).owner))
                    }
                })?;
                Ok((l.size.bytes(), l.align.bytes()))
            })
            .collect::<Res<Vec<_>>>()?;
        let mut order: Vec<usize> = (0..parts.len()).collect();
        order.sort_by_key(|i| (*i != crate::il::coroutine::STATE as usize, cmp::Reverse(parts[*i]), *i));
        let mut at = vec![0u64; parts.len()];
        for (n, &i) in order.iter().enumerate() {
            let (size, align) = parts[i];
            if size == 0 {
                continue;
            }
            let mut taken: Vec<(u64, u64)> = order[..n]
                .iter()
                .filter(|j| parts[**j].0 != 0 && (**j == crate::il::coroutine::STATE as usize || c.clash(i, **j)))
                .map(|j| (at[*j], at[*j] + parts[*j].0))
                .collect();
            taken.sort();
            for (a, b) in taken {
                if at[i] + size > a {
                    at[i] = cmp::max(at[i], b).next_multiple_of(align);
                }
            }
        }
        // An empty struct gives the general form; everything that depends on the fields is replaced.
        let mut l = self.layout(self.unit())?.clone();
        let align = Align::from_bytes(parts.iter().map(|p| p.1).max().unwrap_or(1)).map_err(|e| format!("{e:?}"))?;
        let size = at.iter().zip(&parts).map(|(a, p)| a + p.0).max().unwrap_or(0);
        order.sort_by_key(|i| (at[*i], *i));
        l.fields = FieldsShape::Arbitrary {
            offsets: at.iter().map(|o| Size::from_bytes(*o)).collect(),
            in_memory_order: order.into_iter().map(RustcFieldIdx::new).collect(),
        };
        l.size = Size::from_bytes(size).align_to(align);
        l.align = AbiAlign::new(align);
        l.unadjusted_abi_align = align;
        Ok(l)
    }
    fn delegate(&self, t: Ty<'db>) -> Res<Layout> {
        self.db
            .layout_of_ty(t.store(), self.env.store())
            .map(|l| (*l).clone())
            .map_err(|e| format!("layout of {t:?}: {e:?}"))
    }

    fn adt(
        &self,
        def: AdtId,
        args: GenericArgs<'db>,
        dl: &TargetDataLayout,
        calc: &LayoutCalculator<&TargetDataLayout>,
    ) -> Res<Layout> {
        let fields = |v: VariantId| {
            (0..self.field_count(v)).map(|i| self.layout(self.field_of(v, i, args))).collect::<Res<Vec<_>>>()
        };
        let (attrs, variants) = match def {
            AdtId::StructId(s) => (AttrFlags::repr(self.db, s.into()), vec![fields(s.into())?]),
            AdtId::UnionId(u) => (AttrFlags::repr(self.db, u.into()), vec![fields(u.into())?]),
            AdtId::EnumId(e) => (
                AttrFlags::repr(self.db, e.into()),
                e.enum_variants(self.db).variants.values().map(|v| fields(v.0.into())).collect::<Res<_>>()?,
            ),
        };
        let repr = attrs.unwrap_or_default();
        let variants: IndexVec<RustcEnumVariantIdx, IndexVec<RustcFieldIdx, _>> =
            variants.iter().map(|v: &Vec<&Layout>| v.iter().collect()).collect();
        let err = |e: &dyn std::fmt::Debug| format!("layout of {def:?}: {e:?}");
        if let AdtId::UnionId(_) = def {
            return calc.layout_of_union(&repr, &variants).map_err(|e| err(&e));
        }
        let (no_niche, sized) = match def {
            AdtId::StructId(s) => (
                StructSignature::of(self.db, s)
                    .flags
                    .intersects(StructFlags::IS_UNSAFE_CELL | StructFlags::IS_UNSAFE_PINNED),
                self.always_sized(s),
            ),
            _ => (false, false),
        };
        let discrs = match def {
            AdtId::EnumId(e) => e
                .enum_variants(self.db)
                .variants
                .values()
                .enumerate()
                .map(|(i, v)| {
                    self.db.const_eval_discriminant(v.0).map(|d| (RustcEnumVariantIdx(i), d)).map_err(|e| err(&e))
                })
                .collect::<Res<Vec<_>>>()?,
            _ => vec![],
        };
        if let Some(i) = repr.int {
            let i = Integer::from_attr(dl, i);
            if discrs.iter().any(|(_, d)| cmp::min(Integer::fit_unsigned(*d as u128), Integer::fit_signed(*d)) > i) {
                bail!("discriminant too large for {def:?}");
            }
        }
        calc.layout_of_struct_or_enum(
            &repr,
            &variants,
            matches!(def, AdtId::EnumId(_)),
            no_niche,
            |min, max| discr_type(dl, &repr, min, max),
            discrs.into_iter(),
            sized,
        )
        .map_err(|e| err(&e))
    }

    /// Does the last field keep a known size whatever the parameters?
    fn always_sized(&self, s: StructId) -> bool {
        let v = s.into();
        let n = self.field_count(v);
        if n == 0 {
            return true;
        }
        let infcx = self.it().infer_ctxt().build(TypingMode::non_body_analysis());
        let last = self.db.field_types(v).iter().last().map(|f| f.1.ty().instantiate_identity().skip_norm_wip());
        last.is_none_or(|t| infcx.type_is_sized_modulo_regions(self.db.trait_environment(s.into()), t))
    }
}

fn discr_type(dl: &TargetDataLayout, repr: &ReprOptions, min: i128, max: i128) -> (Integer, bool) {
    if let Some(i) = repr.int {
        return (Integer::from_attr(dl, i), i.is_signed());
    }
    let unsigned = Integer::fit_unsigned(cmp::max(min as u128, max as u128));
    let signed = cmp::max(Integer::fit_signed(min), Integer::fit_signed(max));
    let least = if repr.c() { dl.c_enum_min_size } else { Integer::I8 };
    if unsigned <= signed { (cmp::max(unsigned, least), false) } else { (cmp::max(signed, least), true) }
}
