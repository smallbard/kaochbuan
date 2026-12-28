//! `std::any::type_name` and `module_path!`, in the form that rustc gives them.
use base_db::{Crate, SourceDatabase};
use hir_def::{
    AdtId, CallableDefId, FunctionId, GenericDefId, HasModule, ImplId, ItemContainerId, ItemLoc, Lookup, ModuleId,
    TraitId, signatures::*,
};
use hir_expand::{HirFileId, InFile, MacroCallId};
use hir_ty::{
    InferBodyId,
    next_solver::{DbInterner, GenericArg, GenericArgs, Region, Ty, TyKind},
};
use rustc_type_ir::{
    BoundVar, ExistentialPredicate, INNERMOST, RegionKind, TypeFoldable, TypeFolder, TypeVisitableExt,
    inherent::{IntoKind, Region as _, Term as _},
};

use syntax::{
    SyntaxKind, SyntaxNode,
    ast::{self, AstNode, HasName},
};

use crate::il::ty::Cx;

/// The library promises nothing of this text, but `insta` names its snapshots after it.
pub fn type_name<'db>(cx: &Cx<'db>, t: Ty<'db>) -> String {
    let db = cx.db;
    let list = |v: &mut dyn Iterator<Item = Ty<'db>>| v.map(|t| type_name(cx, t)).collect::<Vec<_>>().join(", ");
    match t.kind() {
        TyKind::Ref(r, t, m) => {
            // Only a lifetime that `for<'a>` declares is written.
            let lifetime = if matches!(r.kind(), RegionKind::ReBound(..)) { "'_ " } else { "" };
            format!("&{lifetime}{}{}", if m.is_not() { "" } else { "mut " }, type_name(cx, t))
        }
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
            let Some(s) = t.callable_sig(cx.it()) else { return "fn".into() };
            let s = if s.has_aliases() { cx.open(s) } else { s.skip_binder() };
            let s = s.fold_with(&mut Bound(cx.it()));
            let out = s.output();
            let end = match out.kind() {
                TyKind::Tuple(t) if t.is_empty() => String::new(),
                _ => format!(" -> {}", type_name(cx, out)),
            };
            let unsafety = if format!("{t:?}").contains("unsafe fn") { "unsafe " } else { "" };
            format!("{unsafety}fn({}){end}", list(&mut s.inputs().iter().copied()))
        }
        TyKind::FnDef(d, args) => match d.0 {
            CallableDefId::FunctionId(f) => function(cx, f, args),
            _ => format!("{t:?}"),
        },
        TyKind::Closure(c, _) => inside(cx, c.0.loc(db).owner),
        TyKind::CoroutineClosure(c, _) => inside(cx, c.0.loc(db).owner),
        TyKind::Coroutine(c, _) => inside(cx, c.0.loc(db).owner),
        TyKind::Dynamic(ps, _) => {
            let li = cx.it().lang_items();
            let bound = |t: Ty<'db>| t.fold_with(&mut Bound(cx.it()));
            let (mut all, mut sugar) = (vec![], false);
            for p in ps {
                match p.skip_binder() {
                    // `Fn(A) -> B`
                    ExistentialPredicate::Trait(t) if [li.Fn, li.FnMut, li.FnOnce].contains(&Some(t.def_id.0)) => {
                        sugar = true;
                        let args = t.args.iter().find_map(|a| a.ty()).map_or("()".into(), |t| type_name(cx, bound(t)));
                        let args = args.strip_suffix(",)").map_or(args.clone(), |a| format!("{a})"));
                        all.push(named(cx, t.def_id.0) + &args);
                    }
                    ExistentialPredicate::Trait(t) => {
                        all.push(named(cx, t.def_id.0) + &generics(cx, t.args, Some(t.def_id.0.into())));
                    }
                    ExistentialPredicate::Projection(p) => {
                        let (Some(t), Some(first)) = (p.term.as_type(), all.first_mut()) else { continue };
                        let t = type_name(cx, if sugar { bound(t) } else { t });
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
        TyKind::Param(_) => "_".into(),
        _ => format!("{t:?}"),
    }
}
/// In the signature of a function, rust-analyzer does not always say that `for<'a>` declares a lifetime.
struct Bound<'db>(DbInterner<'db>);
impl<'db> TypeFolder<DbInterner<'db>> for Bound<'db> {
    fn cx(&self) -> DbInterner<'db> {
        self.0
    }
    fn fold_region(&mut self, r: Region<'db>) -> Region<'db> {
        match r.kind() {
            RegionKind::ReError(_) | RegionKind::ReLateParam(_) => {
                Region::new_anon_bound(self.0, INNERMOST, BoundVar::ZERO)
            }
            _ => r,
        }
    }
}
fn named(cx: &Cx<'_>, t: TraitId) -> String {
    format!("{}::{}", path(cx, t.module(cx.db)), TraitSignature::of(cx.db, t).name.as_str())
}
fn inside(cx: &Cx<'_>, o: InferBodyId<'_>) -> String {
    use hir_def::DefWithBodyId as D;
    let body = match o {
        InferBodyId::DefWithBodyId(D::FunctionId(f)) => function(cx, f, GenericArgs::empty()),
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
        .map(|a| match (a.ty(), a.konst()) {
            (Some(t), _) => type_name(cx, t),
            (_, Some(c)) => cx.len(c).map_or("_".into(), |n| n.to_string()),
            _ => "'_".into(),
        })
        .collect();
    if v.is_empty() { String::new() } else { format!("<{}>", v.join(", ")) }
}
/// `args`: empty if they are not known, then rustc writes `_`.
fn function<'db>(cx: &Cx<'db>, f: FunctionId, args: GenericArgs<'db>) -> String {
    let db = cx.db;
    let (around, of) = match f.lookup(db).container {
        ItemContainerId::ImplId(i) => (implementation(cx, i, args), Some(i.into())),
        ItemContainerId::TraitId(t) => match args.iter().next().and_then(|a| a.ty()) {
            Some(own) => {
                let args = &args.as_slice()[..arity(cx, t.into()).min(args.len())];
                (as_trait(cx, type_name(cx, own), t, args), Some(t.into()))
            }
            None => (named(cx, t), Some(t.into())),
        },
        _ => (path(cx, f.module(db)), None),
    };
    let outer = of.map_or(0, |d| arity(cx, d));
    let own = GenericArgs::new_from_slice(args.as_slice().get(outer..).unwrap_or_default());
    format!("{around}::{}{}", FunctionSignature::of(db, f).name.as_str(), generics(cx, own, None))
}
fn implementation<'db>(cx: &Cx<'db>, i: ImplId, args: GenericArgs<'db>) -> String {
    let args = if args.is_empty() { own_parameters(cx, i.into()) } else { args };
    let t = type_name(cx, cx.db.impl_self_ty(i).instantiate(cx.it(), args).skip_norm_wip());
    match cx.db.impl_trait(i) {
        Some(r) => {
            let r = r.instantiate(cx.it(), args).skip_norm_wip();
            as_trait(cx, t, r.def_id.0, r.args.as_slice())
        }
        None => t,
    }
}
/// `<T as Trait<A>>`. `args`: those of the trait, `Self` first.
fn as_trait<'db>(cx: &Cx<'db>, own: String, t: TraitId, args: &[GenericArg<'db>]) -> String {
    let args = GenericArgs::new_from_slice(args.get(1..).unwrap_or_default());
    format!("<{own} as {}{}>", named(cx, t), generics(cx, args, None))
}
fn own_parameters<'db>(cx: &Cx<'db>, d: GenericDefId) -> GenericArgs<'db> {
    <GenericArgs<'db> as rustc_type_ir::inherent::GenericArgs<_>>::identity_for_item(cx.it(), d.into())
}
fn arity(cx: &Cx<'_>, d: GenericDefId) -> usize {
    own_parameters(cx, d).len()
}
fn path(cx: &Cx<'_>, m: ModuleId) -> String {
    let db = cx.db;
    if let (Some(b), true) = (m.block(db), m.is_block_module(db)) {
        let outer = unsafe { b.module(db).to_static() };
        return around(cx, b.ast_id(db).to_node(db).syntax().clone(), b.ast_id(db).file_id, outer);
    }
    match m.containing_module(db) {
        Some(up) => format!(
            "{}::{}",
            path(cx, unsafe { up.to_static() }),
            m.name(db).map_or(String::new(), |n| n.display(db, m.krate(db).data(db).edition).to_string())
        ),
        None => crate_name(db, m.krate(db)),
    }
}
/// Path of what a block declares: it names the functions, the constants and the closures that contain the block, up to the
/// module `m`, which can itself be another block.
fn around(cx: &Cx<'_>, block: SyntaxNode, file: HirFileId, m: ModuleId) -> String {
    let db = cx.db;
    let outer = m
        .block(db)
        .filter(|_| m.is_block_module(db))
        .map(|b| (b.ast_id(db).file_id, b.ast_id(db).to_ptr(db).text_range()));
    let closure = || "{{closure}}".to_owned();
    let mut names = vec![];
    let mut at = Some(InFile::new(file, block));
    let base = loop {
        let Some(InFile { file_id: file, value: n }) = at else { break path(cx, m) };
        if Some((file, n.text_range())) != outer {
            if let Some(f) = ast::Fn::cast(n.clone()) {
                if f.async_token().is_some() {
                    names.push(closure());
                }
                let owner = n.parent().and_then(|p| p.parent());
                names.extend(f.name().map(|n| n.text().to_string()));
                if let Some(i) = owner.clone().and_then(ast::Impl::cast) {
                    let id = InFile::new(file, file.ast_id_map(db).ast_id(&i));
                    break implementation(cx, ImplId::new(db, ItemLoc { container: m, id }), GenericArgs::empty());
                }
                if let Some(t) = owner.and_then(ast::Trait::cast) {
                    let id = InFile::new(file, file.ast_id_map(db).ast_id(&t));
                    break named(cx, TraitId::new(db, ItemLoc { container: m, id }));
                }
            } else if ast::ClosureExpr::can_cast(n.kind())
                || ast::BlockExpr::cast(n.clone()).is_some_and(|b| b.async_token().is_some())
            {
                names.push(closure());
            } else if let Some(name) =
                ast::Const::cast(n.clone()).map(|c| c.name()).or_else(|| ast::Static::cast(n.clone()).map(|s| s.name()))
            {
                names.push(name.map_or("_".into(), |n| n.text().to_string()));
            } else if ast::Module::can_cast(n.kind()) {
                break path(cx, m);
            }
        } else {
            break path(cx, m);
        }
        at = n.parent().map(|p| InFile::new(file, p)).or_else(|| file.call_node(db));
    };
    names.push(base);
    names.reverse();
    names.join("::")
}
fn crate_name(db: &dyn SourceDatabase, k: Crate) -> String {
    k.extra_data(db).display_name.as_ref().map_or_default(|n| n.crate_name().to_string())
}

/// `None` where rust-analyzer could still be looking for the modules: outside any body.
pub fn module_path(db: &dyn SourceDatabase, call: MacroCallId) -> Option<String> {
    let loc = call.loc(db);
    let (mut names, mut in_body) = (vec![], false);
    let mut at = loc.to_node(db);
    let file = loop {
        in_body |= matches!(at.value.kind(), SyntaxKind::BLOCK_EXPR | SyntaxKind::CONST | SyntaxKind::STATIC);
        if let Some(m) = ast::Module::cast(at.value.clone()) {
            names.push(m.name()?.text().to_string());
        }
        let file = at.file_id;
        at = match (at.value.parent(), file) {
            (Some(p), _) => InFile::new(file, p),
            (None, HirFileId::MacroFile(_)) => file.call_node(db)?,
            (None, HirFileId::FileId(f)) => break f,
        };
    };
    if !in_body {
        return None;
    }
    let mut m = hir_def::nameres::crate_def_map(db, loc.krate).modules_for_file(db, file.file_id(db)).next();
    while let Some(x) = m {
        names.extend(x.name(db).map(|n| n.display(db, loc.krate.data(db).edition).to_string()));
        m = x.containing_module(db).map(|m| unsafe { m.to_static() });
    }
    names.push(crate_name(db, loc.krate));
    names.reverse();
    Some(names.join("::"))
}
