//! Handling of opaque types, detection of defining scope and hidden type.

use hir_def::{
    AssocItemId, AssocItemLoc, DefWithBodyId, FunctionId, HasModule, ItemContainerId, TypeAliasId,
    signatures::ImplSignature,
};
use hir_def::{
    ModuleDefId, expr_store::{Body, path::Path}, resolver::{HasResolver, TypeNs}, src::HasSource, unstable_features::UnstableFeatures,
};
use hir_expand::{HirFileId, MacroCallKind, mod_path::{ModPath, PathKind}, name::Name};
use intern::Symbol;
use syntax::{AstNode, ast::HasAttrs};
use la_arena::ArenaMap;
use rustc_type_ir::inherent::Ty as _;
use syntax::ast;

use crate::{
    ImplTraitId, InferBodyId, InferenceResult,
    db::{HirDatabase, InternedOpaqueTyId},
    lower::{ImplTraitIdx, SelfAndAssocBounds},
    next_solver::{
        DbInterner, ErrorGuaranteed, SolverDefId, StoredEarlyBinder, StoredTy, Ty, TypingMode,
        infer::{DbInternerInferExt, traits::ObligationCause},
        obligation_ctxt::ObligationCtxt,
    },
};

pub(crate) fn opaque_types_defined_by<'db>(
    db: &'db dyn HirDatabase,
    def_id: InferBodyId<'_>,
    result: &mut Vec<SolverDefId<'db>>,
) {
    if let Some(func) = def_id.as_function() {
        // A function may define its own RPITs.
        extend_with_opaques(
            db,
            SelfAndAssocBounds::return_type_impl_traits(db, func),
            |opaque_idx| ImplTraitId::ReturnTypeImplTrait(func, opaque_idx),
            result,
        );
    }

    // kaochbuan : `#[define_opaque]`.
    if let Some(func) = def_id.as_function() {
        for &alias in defined_opaques(db, func) {
            extend_with_opaques(
                db,
                SelfAndAssocBounds::type_alias_impl_traits(db, alias),
                |opaque_idx| ImplTraitId::TypeAliasImplTrait(alias, opaque_idx),
                result,
            );
        }
    }

    let extend_with_taits = |type_alias| {
        extend_with_opaques(
            db,
            SelfAndAssocBounds::type_alias_impl_traits(db, type_alias),
            |opaque_idx| ImplTraitId::TypeAliasImplTrait(type_alias, opaque_idx),
            result,
        );
    };

    // Collect opaques from assoc items.
    let extend_with_atpit_from_assoc_items = |assoc_items: &[(Name, AssocItemId)]| {
        assoc_items
            .iter()
            .filter_map(|&(_, assoc_id)| match assoc_id {
                AssocItemId::TypeAliasId(it) => Some(it),
                AssocItemId::FunctionId(_) | AssocItemId::ConstId(_) => None,
            })
            .for_each(extend_with_taits);
    };
    let extend_with_atpit_from_container = |container| match container {
        ItemContainerId::ImplId(impl_id)
            if ImplSignature::of(db, impl_id).target_trait.is_some() =>
        {
            extend_with_atpit_from_assoc_items(&impl_id.impl_items(db).items);
        }
        ItemContainerId::TraitId(trait_id) => {
            extend_with_atpit_from_assoc_items(&trait_id.trait_items(db).items);
        }
        _ => {}
    };
    match def_id {
        InferBodyId::DefWithBodyId(DefWithBodyId::ConstId(id)) => {
            extend_with_atpit_from_container(id.loc(db).container)
        }
        InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(id)) => {
            extend_with_atpit_from_container(id.loc(db).container)
        }
        InferBodyId::DefWithBodyId(DefWithBodyId::StaticId(_))
        | InferBodyId::DefWithBodyId(DefWithBodyId::VariantId(_))
        | InferBodyId::AnonConstId(_) => {}
    }

    fn extend_with_opaques<'db>(
        db: &'db dyn HirDatabase,
        opaques: &[SelfAndAssocBounds],
        mut make_impl_trait: impl FnMut(ImplTraitIdx) -> ImplTraitId,
        result: &mut Vec<SolverDefId<'db>>,
    ) {
        for (opaque_idx, _) in opaques.iter().enumerate() {
            let opaque_id = InternedOpaqueTyId::new(
                db,
                make_impl_trait(ImplTraitIdx::from_raw(la_arena::RawIdx::from_u32(
                    opaque_idx as u32,
                ))),
            );
            result.push(opaque_id.into());
        }
    }
}

// These are firewall queries to prevent drawing dependencies between infers:

#[salsa::tracked(returns(ref))]
pub(crate) fn rpit_hidden_types(
    db: &dyn HirDatabase,
    function: FunctionId,
) -> ArenaMap<ImplTraitIdx, StoredEarlyBinder<StoredTy>> {
    let infer = InferenceResult::of(db, DefWithBodyId::from(function));
    let mut result = ArenaMap::new();
    for (opaque, hidden_type) in infer.return_position_impl_trait_types(db) {
        result.insert(opaque, StoredEarlyBinder::bind(hidden_type.store()));
    }
    result.shrink_to_fit();
    result
}

#[salsa::tracked(returns(ref))]
pub(crate) fn tait_hidden_types(
    db: &dyn HirDatabase,
    type_alias: TypeAliasId,
) -> ArenaMap<ImplTraitIdx, StoredEarlyBinder<StoredTy>> {
    // Call this first, to not perform redundant work if there are no TAITs.
    let taits_count = SelfAndAssocBounds::type_alias_impl_traits(db, type_alias).len();

    let loc = type_alias.loc(db);
    let module = loc.module(db);
    let interner = DbInterner::new_with(db, module.krate(db));
    let infcx = interner.infer_ctxt().build(TypingMode::non_body_analysis());
    let mut ocx = ObligationCtxt::new(&infcx);
    let cause = ObligationCause::dummy();
    let param_env = db.trait_environment(type_alias.into());

    let defining_bodies = tait_defining_bodies(db, loc);

    let mut result = ArenaMap::with_capacity(taits_count);
    for defining_body in defining_bodies {
        let infer = InferenceResult::of(db, defining_body);
        for (&opaque, hidden_type) in &infer.type_of_opaque {
            let ImplTraitId::TypeAliasImplTrait(opaque_owner, opaque_idx) = opaque.loc(db) else {
                continue;
            };
            if opaque_owner != type_alias {
                continue;
            }
            // In the presence of errors, we attempt to create a unified type from all
            // types. rustc doesn't do that, but this should improve the experience.
            let hidden_type = infcx.insert_type_vars(hidden_type.as_ref());
            match result.entry(opaque_idx) {
                la_arena::Entry::Vacant(entry) => {
                    entry.insert(StoredEarlyBinder::bind(hidden_type.store()));
                }
                la_arena::Entry::Occupied(entry) => {
                    _ = ocx.eq(
                        &cause,
                        param_env,
                        entry.get().get().instantiate_identity().skip_norm_wip(),
                        hidden_type,
                    );
                }
            }
        }
    }

    _ = ocx.try_evaluate_obligations();

    // Fill missing entries.
    for idx in 0..taits_count {
        let idx = la_arena::Idx::from_raw(la_arena::RawIdx::from_u32(idx as u32));
        match result.entry(idx) {
            la_arena::Entry::Vacant(entry) => {
                entry.insert(StoredEarlyBinder::bind(
                    Ty::new_error(interner, ErrorGuaranteed).store(),
                ));
            }
            la_arena::Entry::Occupied(mut entry) => {
                let hidden_type = entry.get().get().skip_binder();
                let hidden_type =
                    infcx.resolve_vars_if_possible(hidden_type).replace_infer_with_error(interner);
                *entry.get_mut() = StoredEarlyBinder::bind(hidden_type.store());
            }
        }
    }

    result
}

fn tait_defining_bodies(
    db: &dyn HirDatabase,
    loc: &AssocItemLoc<ast::TypeAlias>,
) -> Vec<DefWithBodyId> {
    let from_assoc_items = |assoc_items: &[(Name, AssocItemId)]| {
        // Associated Type Position Impl Trait.
        assoc_items
            .iter()
            .filter_map(|&(_, assoc_id)| match assoc_id {
                AssocItemId::FunctionId(it) => Some(it.into()),
                AssocItemId::ConstId(it) => Some(it.into()),
                AssocItemId::TypeAliasId(_) => None,
            })
            .collect()
    };
    match loc.container {
        ItemContainerId::ImplId(impl_id)
            if ImplSignature::of(db, impl_id).target_trait.is_some() =>
        {
            return from_assoc_items(&impl_id.impl_items(db).items);
        }
        ItemContainerId::TraitId(trait_id) => {
            return from_assoc_items(&trait_id.trait_items(db).items);
        }
        _ => {}
    }

    general_tait_definers(db, loc)
}

/// kaochbuan : alias nommés par le `#[define_opaque(…)]` de cette fonction.
#[salsa::tracked(returns(ref))]
fn defined_opaques(db: &dyn HirDatabase, func: FunctionId) -> Box<[TypeAliasId]> {
    let loc = func.loc(db);
    if !UnstableFeatures::query(db, loc.module(db).krate(db)).is_enabled(&Symbol::intern("type_alias_impl_trait"))
        || !mentions_define_opaque(db, loc.id.file_id)
    {
        return Box::default();
    }
    let resolver = func.resolver(db);
    let mut result = Vec::new();
    // `define_opaque` est une macro d'attribut : la fonction est dans ce qu'elle produit, l'attribut dans son appel.
    let mut attrs: Vec<ast::Attr> = loc.source(db).value.attrs().collect();
    let mut file = loc.id.file_id;
    while let Some(call) = file.macro_file()
        && let MacroCallKind::Attr { ast_id, .. } = &call.loc(db).kind
    {
        attrs.extend(ast_id.to_node(db).attrs());
        file = ast_id.file_id;
    }
    for attr in attrs {
        let Some(ast::Meta::TokenTreeMeta(meta)) = attr.meta() else { continue };
        if meta.path().is_none_or(|it| it.syntax().text() != "define_opaque") {
            continue;
        }
        let Some(args) = meta.token_tree() else { continue };
        let args = args.syntax().text().to_string();
        for path in args.trim_matches(['(', ')']).split(',').map(str::trim).filter(|it| !it.is_empty()) {
            let mut segments: Vec<_> = path.split("::").map(|it| it.trim().to_owned()).collect();
            let kind = match &*segments[0] {
                "crate" => PathKind::Crate,
                "self" => PathKind::SELF,
                "super" => PathKind::Super(1),
                _ => PathKind::Plain,
            };
            if kind != PathKind::Plain {
                segments.remove(0);
            }
            let path = ModPath::from_segments(
                kind,
                segments.iter().map(|it| Name::new_symbol_root(Symbol::intern(it))),
            );
            let path = Path::from_known_path_with_no_generic(path);
            if let Some(TypeNs::TypeAliasId(alias)) = resolver.resolve_path_in_type_ns_fully(db, &path) {
                result.push(alias);
            }
        }
    }
    result.into_boxed_slice()
}

/// Évite de lire les attributs de toutes les fonctions.
fn mentions_define_opaque(db: &dyn HirDatabase, file: HirFileId) -> bool {
    db.file_text(file.original_file(db).file_id(db)).text(db).contains("define_opaque")
}

/// Fonctions du même fichier, ou définies dans leurs corps, qui donnent son type à cet alias.
fn general_tait_definers(db: &dyn HirDatabase, loc: &AssocItemLoc<ast::TypeAlias>) -> Vec<DefWithBodyId> {
    let alias = loc.id;
    let file = alias.file_id.original_file(db);
    if !mentions_define_opaque(db, alias.file_id) {
        return Vec::new();
    }
    let mut todo: Vec<FunctionId> = Vec::new();
    let collect = |scope: &hir_def::item_scope::ItemScope, todo: &mut Vec<FunctionId>| {
        todo.extend(scope.declarations().filter_map(|it| match it {
            ModuleDefId::FunctionId(it) => Some(it),
            _ => None,
        }));
        for it in scope.impls() {
            todo.extend(it.impl_items(db).items.iter().filter_map(|&(_, it)| match it {
                AssocItemId::FunctionId(it) => Some(it),
                _ => None,
            }));
        }
    };
    for (_, module) in loc.module(db).def_map(db).modules() {
        if module.definition_source_file_id().original_file(db) == file {
            collect(&module.scope, &mut todo);
        }
    }
    let mut result = Vec::new();
    while let Some(func) = todo.pop() {
        let func_loc = func.loc(db);
        let defines = !defined_opaques(db, func).is_empty();
        if func_loc.id.file_id.original_file(db) != file
            || !defines && !func_loc.source(db).value.syntax().text().to_string().contains("define_opaque")
        {
            continue;
        }
        if defined_opaques(db, func).iter().any(|it| it.loc(db).id == alias) {
            result.push(func.into());
        }
        for (_, map) in Body::of(db, func.into()).blocks(db) {
            map.modules().for_each(|(_, module)| collect(&module.scope, &mut todo));
        }
    }
    result
}
