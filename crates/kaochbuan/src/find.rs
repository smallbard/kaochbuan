//! Recherche d'éléments précis de la bibliothèque standard, et lecture d'attributs dans la syntaxe.
use base_db::{Crate, CrateOrigin, LangCrateOrigin, all_crates};
use hir_def::{AdtId, FunctionId, HasModule, Lookup, ModuleDefId, StaticId, nameres::crate_def_map, src::HasSource};
use hir_ty::{db::HirDatabase, method_resolution::InherentImpls, next_solver::SimplifiedType};
use syntax::{AstNode, ast::HasAttrs};

use crate::ty::name;

pub fn lang_crate(db: &dyn HirDatabase, which: LangCrateOrigin) -> Option<Crate> {
    all_crates(db).iter().copied().find(|k| matches!(k.data(db).origin, CrateOrigin::Lang(o) if o == which))
}
fn item(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str]) -> Option<(Option<ModuleDefId>, Option<ModuleDefId>)> {
    let map = crate_def_map(db, lang_crate(db, krate)?);
    let (last, modules) = path.split_last()?;
    let mut at = map.root_module_id();
    for m in modules { at = *map[at].children.get(&name(m))?; }
    let r = map[at].scope.get(&name(last));
    Some((r.values.map(|v| v.def), r.types.map(|v| v.def)))
}
/// Fonction libre, même privée : `["panicking", "panic"]`.
pub fn function(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str]) -> Option<FunctionId> {
    match item(db, krate, path)?.0? { ModuleDefId::FunctionId(f) => Some(f), _ => None }
}
pub fn type_of(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str]) -> Option<ModuleDefId> { item(db, krate, path)?.1 }
pub fn trait_method(db: &dyn HirDatabase, krate: LangCrateOrigin, path: &[&str], method: &str) -> Option<FunctionId> {
    let ModuleDefId::TraitId(t) = item(db, krate, path)?.1? else { return None };
    t.trait_items(db).method_by_name(&name(method))
}
/// Méthode propre à un type, cherchée dans la crate qui le définit.
pub fn inherent(db: &dyn HirDatabase, adt: AdtId, method: &str) -> Option<FunctionId> {
    let impls = InherentImpls::for_crate(db, adt.krate(db));
    impls.for_self_ty(&SimplifiedType::Adt(adt.into())).iter().find_map(|i| i.impl_items(db).items.iter().find_map(|(n, it)| match it {
        hir_def::AssocItemId::FunctionId(f) if n.as_str() == method => Some(*f), _ => None,
    }))
}

/// Attributs actifs, `cfg_attr` compris.
fn attrs(db: &dyn HirDatabase, k: Crate, n: &impl HasAttrs) -> Vec<String> {
    let mut v = vec![];
    hir_expand::attrs::expand_cfg_attr(n.attrs(), || k.cfg_options(db), |m, _| { v.push(m.syntax().text().to_string()); std::ops::ControlFlow::<()>::Continue(()) });
    v
}
fn has(v: &[String], attr: &str) -> bool { v.iter().any(|a| a.split(|c: char| !(c.is_alphanumeric() || c == '_')).next() == Some(attr)) }
fn value(v: &[String], attr: &str) -> Option<String> {
    v.iter().find_map(|a| { let (n, v) = a.split_once('=')?; (n.trim() == attr).then(|| v.trim().trim_matches('"').to_owned()) })
}
pub fn is_track_caller(db: &dyn HirDatabase, f: FunctionId) -> bool { has(&attrs(db, f.krate(db), &f.lookup(db).source(db).value), "track_caller") }
/// Nom du symbole d'une fonction externe.
pub fn symbol(db: &dyn HirDatabase, f: FunctionId, plain: &str) -> String { value(&attrs(db, f.krate(db), &f.lookup(db).source(db).value), "link_name").unwrap_or_else(|| plain.to_owned()) }

pub struct StaticInfo { pub thread_local: bool, pub symbol: String, pub weak: bool }
pub fn static_info(db: &dyn HirDatabase, s: StaticId) -> StaticInfo {
    let v = attrs(db, s.krate(db), &s.lookup(db).source(db).value);
    let plain = hir_def::signatures::StaticSignature::of(db, s).name.as_str().to_owned();
    StaticInfo { thread_local: has(&v, "thread_local"), weak: value(&v, "linkage").is_some_and(|l| l.contains("weak")), symbol: value(&v, "link_name").unwrap_or(plain) }
}
/// Variante marquée `#[default]`.
pub fn default_variant(db: &dyn HirDatabase, e: hir_def::EnumId) -> Option<u32> {
    e.enum_variants(db).variants.values().position(|v| has(&attrs(db, e.krate(db), &v.0.lookup(db).source(db).value), "default")).map(|i| i as u32)
}
/// Lien entre le corps d'une fonction, constante ou statique et sa syntaxe.
pub trait Sources<'db> { fn source_map(&self, db: &'db dyn HirDatabase) -> Option<&'db hir_def::expr_store::BodySourceMap>; }
impl<'db> Sources<'db> for hir_ty::InferBodyId<'db> {
    fn source_map(&self, db: &'db dyn HirDatabase) -> Option<&'db hir_def::expr_store::BodySourceMap> {
        let hir_ty::InferBodyId::DefWithBodyId(id) = *self else { return None };
        Some(&hir_def::expr_store::Body::with_source_map(db, id).1)
    }
}
/// Noms des macros que rust-analyzer n'a pas trouvées dans un corps.
pub fn unresolved_macros<'db>(db: &'db dyn HirDatabase, owner: hir_ty::InferBodyId<'db>) -> impl Iterator<Item = String> + 'db {
    use hir_def::expr_store::ExpressionStoreDiagnostics::UnresolvedMacroCall;
    owner.source_map(db).into_iter().flat_map(|m| m.diagnostics()).filter_map(|d| match d { UnresolvedMacroCall { path, .. } => path.segments().last().map(|n| n.as_str().to_owned()), _ => None })
}
/// La fonction vient-elle d'un appel à cette macro ?
pub fn made_by(db: &dyn HirDatabase, f: FunctionId, name: &str) -> bool {
    let Some(m) = f.lookup(db).id.file_id.macro_file() else { return false };
    m.loc(db).to_node(db).value.text().to_string().trim_start().starts_with(&format!("{name}!"))
}
