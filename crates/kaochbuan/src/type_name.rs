//! `std::any::type_name`, in the form that rustc gives it.
use hir_def::{AdtId, CallableDefId, GenericDefId, HasModule, ModuleId, TraitId, signatures::*};
use hir_ty::{
    InferBodyId,
    next_solver::{GenericArgs, Ty, TyKind},
};
use rustc_type_ir::{
    ExistentialPredicate,
    inherent::{IntoKind, Term as _},
};

use crate::ty::Cx;

/// The library promises nothing of this text. Here, an item declared in a function does not name this function.
pub fn type_name<'db>(cx: &Cx<'db>, t: Ty<'db>) -> String {
    let db = cx.db;
    let list = |v: &mut dyn Iterator<Item = Ty<'db>>| v.map(|t| type_name(cx, t)).collect::<Vec<_>>().join(", ");
    match t.kind() {
        TyKind::Ref(_, t, m) => format!("&{}{}", if m.is_not() { "" } else { "mut " }, type_name(cx, t)),
        TyKind::RawPtr(t, m) => format!("*{} {}", if m.is_not() { "const" } else { "mut" }, type_name(cx, t)),
        TyKind::Slice(t) => format!("[{}]", type_name(cx, t)),
        TyKind::Array(t, n) => {
            format!("[{}; {}]", type_name(cx, t), cx.len(n).map_or("_".into(), |n| n.to_string()))
        }
        TyKind::Tuple(ts) => format!("({}{})", list(&mut ts.iter()), if ts.len() == 1 { "," } else { "" }),
        TyKind::Adt(a, args) => {
            let (m, name) = match a.def_id() {
                AdtId::StructId(s) => (s.module(db), &StructSignature::of(db, s).name),
                AdtId::EnumId(s) => (s.module(db), &EnumSignature::of(db, s).name),
                AdtId::UnionId(s) => (s.module(db), &UnionSignature::of(db, s).name),
            };
            format!("{}::{}{}", path(cx, m), name.as_str(), generics(cx, args, Some(a.def_id().into())))
        }
        TyKind::FnPtr(..) => {
            let Some(s) = t.callable_sig(cx.it()).map(|s| cx.open(s)) else { return "fn".into() };
            let out = s.output();
            let end = match out.kind() {
                TyKind::Tuple(t) if t.is_empty() => String::new(),
                _ => format!(" -> {}", type_name(cx, out)),
            };
            let unsafety = if format!("{t:?}").contains("unsafe fn") { "unsafe " } else { "" };
            format!("{unsafety}fn({}){end}", list(&mut s.inputs().iter().copied()))
        }
        TyKind::FnDef(d, args) => match d.0 {
            CallableDefId::FunctionId(f) => {
                let name = FunctionSignature::of(db, f).name.as_str().to_owned();
                format!("{}::{name}{}", path(cx, f.module(db)), generics(cx, args, None))
            }
            _ => format!("{t:?}"),
        },
        TyKind::Closure(c, _) => inside(cx, c.0.loc(db).owner),
        TyKind::CoroutineClosure(c, _) => inside(cx, c.0.loc(db).owner),
        TyKind::Coroutine(c, _) => inside(cx, c.0.loc(db).owner),
        TyKind::Dynamic(ps, _) => {
            let li = cx.it().lang_items();
            let (mut all, mut sugar) = (vec![], false);
            for p in ps {
                match p.skip_binder() {
                    // `Fn(A) -> B`
                    ExistentialPredicate::Trait(t) if [li.Fn, li.FnMut, li.FnOnce].contains(&Some(t.def_id.0)) => {
                        sugar = true;
                        let args = t.args.iter().find_map(|a| a.ty()).map_or("()".into(), |t| type_name(cx, t));
                        let args = args.strip_suffix(",)").map_or(args.clone(), |a| format!("{a})"));
                        all.push(named(cx, t.def_id.0) + &args);
                    }
                    ExistentialPredicate::Trait(t) => {
                        all.push(named(cx, t.def_id.0) + &generics(cx, t.args, Some(t.def_id.0.into())));
                    }
                    ExistentialPredicate::Projection(p) => {
                        let (Some(t), Some(first)) = (p.term.as_type(), all.first_mut()) else { continue };
                        let t = type_name(cx, t);
                        if sugar {
                            if t != "()" {
                                *first += &format!(" -> {t}");
                            }
                            continue;
                        }
                        let hir_ty::next_solver::TermId::TypeAliasId(name) = p.def_id.0 else { continue };
                        let t = format!("{} = {t}", TypeAliasSignature::of(db, name).name.as_str());
                        *first = match first.strip_suffix('>') {
                            Some(s) => format!("{s}, {t}>"),
                            None => format!("{first}<{t}>"),
                        };
                    }
                    ExistentialPredicate::AutoTrait(t) => all.push(named(cx, t.0)),
                }
            }
            format!("dyn {}", all.join(" + "))
        }
        _ => format!("{t:?}"),
    }
}
fn named(cx: &Cx<'_>, t: TraitId) -> String {
    format!("{}::{}", path(cx, t.module(cx.db)), TraitSignature::of(cx.db, t).name.as_str())
}
fn inside(cx: &Cx<'_>, o: InferBodyId<'_>) -> String {
    use hir_def::DefWithBodyId as D;
    let body = match o {
        InferBodyId::DefWithBodyId(D::FunctionId(f)) => {
            format!("{}::{}", path(cx, f.module(cx.db)), FunctionSignature::of(cx.db, f).name.as_str())
        }
        _ => "{{constant}}".into(),
    };
    body + "::{{closure}}"
}
/// `of`: the definition whose default parameters are left out.
fn generics<'db>(cx: &Cx<'db>, args: GenericArgs<'db>, of: Option<GenericDefId>) -> String {
    let mut n = args.len();
    if let Some(d) = of {
        let defaults = cx.db.generic_defaults(d);
        // The arguments of a `dyn Trait` do not contain `Self`: its defaults would be shifted.
        while !matches!(d, GenericDefId::TraitId(_))
            && n > 0
            && defaults.get(n - 1).is_some_and(|e| {
                let e = e.instantiate(cx.it(), args).skip_norm_wip();
                e.ty().is_some_and(|t| args.as_slice()[n - 1].ty() == Some(cx.norm(t)))
            })
        {
            n -= 1;
        }
    }
    let v: Vec<String> = args
        .iter()
        .take(n)
        .filter_map(|a| match (a.ty(), a.konst()) {
            (Some(t), _) => Some(type_name(cx, t)),
            (_, Some(c)) => Some(cx.len(c).map_or("_".into(), |n| n.to_string())),
            _ => None,
        })
        .collect();
    if v.is_empty() { String::new() } else { format!("<{}>", v.join(", ")) }
}
fn path(cx: &Cx<'_>, m: ModuleId) -> String {
    let mut names: Vec<String> = vec![];
    let mut at = Some(m);
    while let Some(m) = at {
        names.extend(m.name(cx.db).map(|n| n.as_str().to_owned()));
        at = m.containing_module(cx.db);
    }
    let k = m.krate(cx.db).extra_data(cx.db).display_name.as_ref().map(|n| n.crate_name().to_string());
    names.push(k.unwrap_or_default());
    names.reverse();
    names.join("::")
}
