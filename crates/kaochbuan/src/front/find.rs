//! Finding specific items of the standard library, and reading attributes in the syntax.
use std::ops::ControlFlow;

use base_db::{Crate, CrateOrigin, LangCrateOrigin, all_crates};
use hir_def::{
    AdtId, FunctionId, HasModule, Lookup, ModuleDefId, ModuleId, StaticId,
    nameres::{MacroSubNs, crate_def_map},
    resolver::HasResolver,
    src::HasSource,
};
use hir_expand::{AstId, ExpandTo, HirFileId, InFile, mod_path::ModPath};
use hir_ty::{db::HirDatabase, method_resolution::InherentImpls, next_solver::SimplifiedType};
use syntax::{
    AstNode,
    ast::{self, HasAttrs},
};

use crate::il::ty::name;

pub fn lang_crate(db: &dyn HirDatabase, which: LangCrateOrigin) -> Option<Crate> {
    all_crates(db).iter().copied().find(|k| matches!(k.data(db).origin, CrateOrigin::Lang(o) if o == which))
}
fn item(
    db: &dyn HirDatabase,
    krate: LangCrateOrigin,
    path: &[&str],
) -> Option<(Option<ModuleDefId>, Option<ModuleDefId>)> {
    let map = crate_def_map(db, lang_crate(db, krate)?);
    let (last, modules) = path.split_last()?;
    let mut at = map.root_module_id();
    for m in modules {
        at = *map[at].children.get(&name(m))?;
    }
    let r = map[at].scope.get(&name(last));
    Some((r.values.map(|v| v.def), r.types.map(|v| v.def)))
}
/// Free function, even private: `["panicking", "panic"]`.
pub fn function(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str]) -> Option<FunctionId> {
    match item(db, krate, path)?.0? {
        ModuleDefId::FunctionId(f) => Some(f),
        _ => None,
    }
}
pub fn type_of(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str]) -> Option<ModuleDefId> {
    item(db, krate, path)?.1
}
/// `String` of the program.
pub fn string(db: &dyn HirDatabase) -> Option<AdtId> {
    match type_of(db, LangCrateOrigin::Alloc, &["string", "String"])? {
        ModuleDefId::AdtId(a) => Some(a),
        _ => None,
    }
}
pub fn trait_method(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str], method: &str) -> Option<FunctionId> {
    let ModuleDefId::TraitId(t) = item(db, krate, path)?.1? else { return None };
    t.trait_items(db).method_by_name(&name(method))
}
/// Inherent method of a type, looked up in the crate that defines it.
pub fn inherent(db: &dyn HirDatabase, adt: AdtId, method: &str) -> Option<FunctionId> {
    let impls = InherentImpls::for_crate(db, adt.krate(db));
    impls.for_self_ty(&SimplifiedType::Adt(adt.into())).iter().find_map(|i| {
        i.impl_items(db).items.iter().find_map(|(n, it)| match it {
            hir_def::AssocItemId::FunctionId(f) if n.as_str() == method => Some(*f),
            _ => None,
        })
    })
}

/// Active attributes, `cfg_attr` included.
pub(crate) fn attrs(db: &dyn HirDatabase, k: Crate, n: &impl HasAttrs) -> Vec<String> {
    let mut v = vec![];
    hir_expand::attrs::expand_cfg_attr(
        n.attrs(),
        || k.cfg_options(db),
        |m, _| {
            v.push(m.syntax().text().to_string());
            ControlFlow::<()>::Continue(())
        },
    );
    v
}
fn has(v: &[String], attr: &str) -> bool {
    v.iter().any(|a| a.split(|c: char| !(c.is_alphanumeric() || c == '_')).next() == Some(attr))
}
fn value(v: &[String], attr: &str) -> Option<String> {
    v.iter().find_map(|a| {
        let (n, v) = a.split_once('=')?;
        (n.trim() == attr).then(|| v.trim().trim_matches('"').to_owned())
    })
}
pub fn is_track_caller(db: &dyn HirDatabase, f: FunctionId) -> bool {
    has(&attrs(db, f.krate(db), &f.lookup(db).source(db).value), "track_caller")
}
/// `const` function of `std` for which `&f(…)` denotes a static, like `RawWakerVTable::new`.
pub fn is_promotable(db: &dyn HirDatabase, f: FunctionId) -> bool {
    let k = f.krate(db);
    k.data(db).origin.is_lang() && has(&attrs(db, k, &f.lookup(db).source(db).value), "rustc_promotable")
}
/// Symbol name of an external function.
pub fn symbol(db: &dyn HirDatabase, f: FunctionId, plain: &str) -> String {
    link_name(db, f.module(db), f.lookup(db).source(db)).unwrap_or_else(|| plain.to_owned())
}
/// Value of `#[link_name = …]`, which macros of the program may compute.
fn link_name(db: &dyn HirDatabase, m: ModuleId, src: InFile<impl HasAttrs>) -> Option<String> {
    let e = hir_expand::attrs::expand_cfg_attr(
        src.value.attrs(),
        || m.krate(db).cfg_options(db),
        |a, _| match a {
            ast::Meta::KeyValueMeta(a) if a.path().is_some_and(|p| p.syntax().text() == "link_name") => {
                ControlFlow::Break(a.expr())
            }
            _ => ControlFlow::Continue(()),
        },
    )??;
    text(db, m, src.file_id, e)
}
/// Text given by an attribute expression, macros expanded: same process as rust-analyzer for `#[doc]`.
fn text(db: &dyn HirDatabase, m: ModuleId, file: HirFileId, e: ast::Expr) -> Option<String> {
    let call = match e {
        ast::Expr::ParenExpr(e) => return text(db, m, file, e.expr()?),
        ast::Expr::Literal(l) => {
            return match l.kind() {
                ast::LiteralKind::String(s) => s.value().ok().map(Into::into),
                _ => None,
            };
        }
        ast::Expr::MacroExpr(e) => e.macro_call()?,
        _ => return None,
    };
    let (spans, resolver) = (file.span_map(db), m.resolver(db));
    let (limit, depth) = (resolver.top_level_def_map().recursion_limit(), file.macro_expansion_depth(db));
    if depth >= limit {
        return None;
    }
    let path = ModPath::from_src(db, call.path()?, &mut |r| spans.span_for_range(r).ctx)?;
    let id = AstId::new(file, file.ast_id_map(db).ast_id(&call));
    let at = spans.span_for_range(call.syntax().text_range()).ctx;
    let find = |p: &ModPath| resolver.resolve_path_as_macro_def(db, p, Some(MacroSubNs::Bang));
    let made = hir_def::macro_call_as_call_id(
        db,
        id,
        &path,
        at,
        ExpandTo::Expr,
        m.krate(db),
        depth + 1,
        limit,
        find,
        &mut |_, _| (),
    )
    .ok()?
    .value?;
    let e = made.parse_macro_expansion(db).value.0.clone().cast::<ast::Expr>()?.tree();
    text(db, m, made.into(), e)
}

/// Libraries named by the `#[link]`s of the `extern` block that declares an item.
pub fn links(db: &dyn HirDatabase, c: hir_def::ItemContainerId, k: Crate) -> Vec<crate::runtime::libs::Lib> {
    let hir_def::ItemContainerId::ExternBlockId(b) = c else { return vec![] };
    attrs(db, k, &b.lookup(db).source(db).value)
        .iter()
        .filter_map(|a| {
            let list = a.strip_prefix("link")?.trim().strip_prefix('(')?.strip_suffix(')')?;
            let get = |key: &str| {
                list.split(',').find_map(|p| {
                    let (n, v) = p.split_once('=')?;
                    (n.trim() == key).then(|| v.trim().trim_matches('"').to_owned())
                })
            };
            Some(crate::runtime::libs::Lib {
                name: get("name")?,
                fixed: get("kind").is_some_and(|k| k == "static"),
                verbatim: list.contains("+verbatim"),
            })
        })
        .collect()
}

pub struct StaticInfo {
    pub thread_local: bool,
    pub symbol: String,
    pub weak: bool,
}
pub fn static_info(db: &dyn HirDatabase, s: StaticId) -> StaticInfo {
    let src = s.lookup(db).source(db);
    let v = attrs(db, s.krate(db), &src.value);
    let plain = hir_def::signatures::StaticSignature::of(db, s).name.as_str().to_owned();
    StaticInfo {
        thread_local: has(&v, "thread_local"),
        weak: value(&v, "linkage").is_some_and(|l| l.contains("weak")),
        symbol: link_name(db, s.module(db), src).unwrap_or(plain),
    }
}
/// Variant marked `#[default]`.
pub fn default_variant(db: &dyn HirDatabase, e: hir_def::EnumId) -> Option<u32> {
    e.enum_variants(db)
        .variants
        .values()
        .position(|v| has(&attrs(db, e.krate(db), &v.0.lookup(db).source(db).value), "default"))
        .map(|i| i as u32)
}
/// Link between the body of a function, constant or static and its syntax.
pub trait Sources<'db> {
    fn source_map(&self, db: &'db dyn HirDatabase) -> Option<&'db hir_def::expr_store::BodySourceMap>;
}
impl<'db> Sources<'db> for hir_ty::InferBodyId<'db> {
    fn source_map(&self, db: &'db dyn HirDatabase) -> Option<&'db hir_def::expr_store::BodySourceMap> {
        let hir_ty::InferBodyId::DefWithBodyId(id) = *self else { return None };
        Some(&hir_def::expr_store::Body::with_source_map(db, id).1)
    }
}
/// Names of the macros that rust-analyzer did not find in a body.
pub fn unresolved_macros<'db>(
    db: &'db dyn HirDatabase,
    owner: hir_ty::InferBodyId<'db>,
) -> impl Iterator<Item = String> + 'db {
    use hir_def::expr_store::ExpressionStoreDiagnostics::UnresolvedMacroCall;
    owner.source_map(db).into_iter().flat_map(|m| m.diagnostics()).filter_map(|d| match d {
        UnresolvedMacroCall { path, .. } => path.segments().last().map(|n| n.as_str().to_owned()),
        _ => None,
    })
}
/// Does the function come from a call to this macro?
pub fn made_by(db: &dyn HirDatabase, f: FunctionId, name: &str) -> bool {
    let Some(m) = f.lookup(db).id.file_id.macro_file() else { return false };
    m.loc(db).to_node(db).value.text().to_string().trim_start().starts_with(&format!("{name}!"))
}
