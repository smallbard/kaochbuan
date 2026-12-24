//! Rechargement à chaud : applique des fichiers modifiés à une machine en marche.
//!
//! rust-analyzer met sa base à jour, puis on compare l'IL des corps du workspace déjà traduits. Seuls ceux qui
//! diffèrent changent : leur case de la table est vidée, et le prochain appel prend le nouveau code.
use std::{collections::{BTreeMap, HashMap, HashSet}, ops::ControlFlow, time::{Duration, Instant}};

use hir_def::{CallableDefId, DefWithBodyId, FunctionId, HasModule, expr_store, signatures::{FunctionSignature, StaticSignature}};
use hir_ty::{InferBodyId, InferenceResult, next_solver::{DbInterner, Ty, TyKind}};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use rustc_type_ir::{TypeSuperVisitable, TypeVisitable, TypeVisitor, inherent::IntoKind};
use syntax::{AstNode, Edition, SourceFile, SyntaxNode, WalkEvent, ast::{self, HasName}};

use crate::{interp::{Key, Machine}, il::Inst};

/// Effet d'un rechargement.
#[derive(Debug, Default)]
pub struct Report {
    /// Corps remplacés.
    pub changed: Vec<String>,
    /// Corps qui ne se traduisent plus : les appeler panique avec ce message.
    pub broken: Vec<(String, String)>,
    pub warnings: Vec<String>,
    /// Motif de redémarrage : rien d'autre n'a été fait que la mise à jour des sources.
    pub restart: Option<String>,
    /// Tout le code du workspace est à retraduire, pas seulement les corps modifiés.
    pub wide: bool,
    /// Mise à jour des sources, comparaison, traduction.
    pub times: [Duration; 3],
}

/// Ce qui décide de la portée d'un changement : les types d'un côté, le reste hors des corps de l'autre.
#[derive(PartialEq, Default)]
struct Shape { types: BTreeMap<String, String>, rest: String }

fn tokens(n: &SyntaxNode, skip: &dyn Fn(&SyntaxNode) -> bool, out: &mut String) {
    let mut walk = n.preorder_with_tokens();
    while let Some(e) = walk.next() {
        match e {
            WalkEvent::Enter(syntax::NodeOrToken::Node(c)) if &c != n && skip(&c) => walk.skip_subtree(),
            WalkEvent::Enter(syntax::NodeOrToken::Token(t)) if !t.kind().is_trivia() => { out.push_str(t.text()); out.push(' '); }
            _ => {}
        }
    }
}
fn is_type(n: &SyntaxNode) -> bool { ast::Struct::can_cast(n.kind()) || ast::Enum::can_cast(n.kind()) || ast::Union::can_cast(n.kind()) }
fn shape(text: &str) -> Shape {
    let tree = SourceFile::parse(text, Edition::CURRENT).tree();
    let mut s = Shape::default();
    for n in tree.syntax().descendants().filter(is_type) {
        // Chemin : les noms des éléments englobants.
        let name = |n: &SyntaxNode| ast::AnyHasName::cast(n.clone()).and_then(|n| n.name()).map(|n| n.text().to_string());
        let path: Vec<String> = n.ancestors().filter_map(|a| name(&a)).collect();
        let mut t = String::new();
        tokens(&n, &|_| false, &mut t);
        s.types.entry(path.into_iter().rev().collect::<Vec<_>>().join("::")).or_default().push_str(&t);
    }
    // Une fonction libre ou inhérente ne compte pas : ses appelants changent d'eux-mêmes avec elle.
    let free = |n: &SyntaxNode| ast::Fn::can_cast(n.kind()) && !n.ancestors().skip(1).any(|a| ast::Trait::can_cast(a.kind()) || ast::Impl::cast(a).is_some_and(|i| i.trait_().is_some()));
    let skip = |n: &SyntaxNode| is_type(n) || free(n)
        || ast::BlockExpr::can_cast(n.kind()) && n.parent().is_some_and(|p| ast::Fn::can_cast(p.kind()))
        || ast::Expr::can_cast(n.kind()) && n.parent().is_some_and(|p| ast::Static::can_cast(p.kind()));
    tokens(tree.syntax(), &skip, &mut s.rest);
    // Implémentations et constantes placées à l'intérieur des corps.
    for n in tree.syntax().descendants().filter(|n| (ast::Impl::can_cast(n.kind()) || ast::Const::can_cast(n.kind())) && n.ancestors().skip(1).any(|a| ast::BlockExpr::can_cast(a.kind()))) { tokens(&n, &skip, &mut s.rest); }
    s
}
/// Première erreur de syntaxe : (ligne, message).
pub fn syntax_error(text: &str) -> Option<(usize, String)> {
    let p = SourceFile::parse(text, Edition::CURRENT);
    let e = p.errors().into_iter().next()?;
    Some((text[..usize::from(e.range().start())].bytes().filter(|b| *b == b'\n').count() + 1, e.to_string()))
}

/// Ce qu'un type ou une instance peut mentionner.
pub enum Def<'db> { Fn(FunctionId), Closure(InferBodyId<'db>), Other(base_db::Crate) }
struct Find<'a, 'db> { m: &'a Machine<'db>, hit: &'a dyn Fn(Def<'db>) -> bool }
impl<'db> TypeVisitor<DbInterner<'db>> for Find<'_, 'db> {
    type Result = ControlFlow<()>;
    fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
        let db = self.m.cx.db;
        let hit = match t.kind() {
            TyKind::Adt(a, _) => (self.hit)(Def::Other(a.def_id().module(db).krate(db))),
            TyKind::FnDef(d, _) => match d.0 { CallableDefId::FunctionId(f) => (self.hit)(Def::Fn(f)), CallableDefId::StructId(s) => (self.hit)(Def::Other(s.module(db).krate(db))), CallableDefId::EnumVariantId(v) => (self.hit)(Def::Other(v.module(db).krate(db))) },
            TyKind::Closure(c, _) => (self.hit)(Def::Closure(c.0.loc(db).owner)),
            _ => false,
        };
        if hit { ControlFlow::Break(()) } else { t.super_visit_with(self) }
    }
}
fn owner_crate(m: &Machine<'_>, o: InferBodyId<'_>) -> base_db::Crate { o.expression_store_owner(m.cx.db).krate(m.cx.db) }

impl<'db> Machine<'db> {
    fn is_local(&self, k: base_db::Crate) -> bool { k.data(self.cx.db).origin.is_local() }
    fn mentions(&self, t: impl TypeVisitable<DbInterner<'db>>, hit: &dyn Fn(Def<'db>) -> bool) -> bool { t.visit_with(&mut Find { m: self, hit }).is_break() }
    fn inst_mentions(&self, i: &Inst<'db>, hit: &dyn Fn(Def<'db>) -> bool) -> bool {
        match *i {
            Inst::Fn(f, a) => hit(Def::Fn(f)) || self.mentions(a, hit),
            Inst::Closure(c, a) => hit(Def::Closure(c.loc(self.cx.db).owner)) || self.mentions(a, hit),
            Inst::Const(c, a) => hit(Def::Other(c.krate(self.cx.db))) || self.mentions(a, hit),
            Inst::Static(s) => hit(Def::Other(s.krate(self.cx.db))),
            Inst::Inline(o, _, _, a) => hit(Def::Closure(o)) || self.mentions(a, hit),
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) => self.mentions(t, hit),
            Inst::CallShim { self_ty, args, ret, .. } => self.mentions(self_ty, hit) || self.mentions(args, hit) || self.mentions(ret, hit),
            Inst::Derive(_, _, t, a) => self.mentions(t, hit) || self.mentions(a, hit),
            Inst::StartPanic => false,
        }
    }
    fn in_workspace(&self, d: Def<'db>) -> bool {
        self.is_local(match d { Def::Fn(f) => f.krate(self.cx.db), Def::Closure(o) => owner_crate(self, o), Def::Other(k) => k })
    }
    /// Vrai pour le code que l'utilisateur peut modifier : il ne doit pas être recopié chez ses appelants.
    pub fn editable(&self, i: &Inst<'db>) -> bool { self.live && matches!(*i, Inst::Fn(f, _) if self.is_local(f.krate(self.cx.db))) }

    fn owner(&self, k: &Key<'db>) -> InferBodyId<'db> { match *k { Key::Item(o) | Key::Inline(o, ..) => o, Key::Closure(c) => c.loc(self.cx.db).owner } }
    /// Adresses des résultats de rust-analyzer pour ce corps : elles ne bougent que s'il l'a recalculé.
    fn stamp(&self, o: InferBodyId<'db>) -> (usize, usize) {
        let db = self.cx.db;
        (expr_store::ExpressionStore::of(db, o.expression_store_owner(db)) as *const _ as usize, InferenceResult::of(db, o) as *const _ as usize)
    }
    fn stamps(&self) -> HashMap<InferBodyId<'db>, (usize, usize)> {
        let owners: HashSet<_> = self.bodies.borrow().keys().map(|k| self.owner(k)).collect();
        owners.into_iter().filter(|o| self.is_local(owner_crate(self, *o))).map(|o| (o, self.stamp(o))).collect()
    }

    /// Applique le nouveau texte de ces fichiers. `None` : à retenter, une traduction est en cours.
    ///
    /// # Safety
    /// `db` doit être la base de cette machine, sans autre poignée ; aucun autre code ne doit s'en servir
    /// en dehors de la machine.
    pub unsafe fn reload(&self, db: *mut RootDatabase, files: &[(vfs::FileId, String)]) -> Option<Report> {
        self.inside(|| (self.translating.get() == 0).then(|| unsafe { self.reload_alone(db, files) }))
    }
    unsafe fn reload_alone(&self, db: *mut RootDatabase, files: &[(vfs::FileId, String)]) -> Report {
        let mut r = Report::default();
        let start = Instant::now();
        let before = self.stamps();
        let mut change = ChangeWithProcMacros::default();
        for (f, text) in files {
            let (old, new) = (shape(self.cx.db.file_text(*f).text(self.cx.db)), shape(text));
            for (name, def) in &old.types {
                if new.types.get(name) != Some(def) { r.restart = Some(format!("le type {name} a changé")); }
            }
            r.wide |= old.rest != new.rest;
            // Le code compilé d'une dépendance native ne se remplace pas.
            if let Some(b) = &self.bridge && base_db::relevant_crates(self.cx.db, *f).iter().any(|k| b.runs(*k)) { r.restart = Some("une dépendance exécutée en natif a changé".into()); }
            change.change_file(*f, Some(crate::project::fix(self.cx.db, *f, text).unwrap_or_else(|| text.clone())));
        }
        // Les autres threads attendent le verrou, hors de toute requête : la base est à nous.
        unsafe { (*db).apply_change(change); }
        r.times[0] = start.elapsed();
        if r.restart.is_some() { return r; }
        self.version.set(self.version.get() + 1);
        self.cx.refresh();
        self.tracked.borrow_mut().retain(|f, _| !self.is_local(f.krate(self.cx.db)));

        // Corps recalculés, puis ceux dont l'IL diffère vraiment.
        let start = Instant::now();
        let touched: HashSet<InferBodyId<'db>> = before.iter().filter(|(o, s)| self.stamp(**o) != **s).map(|(o, _)| *o).collect();
        let keys: Vec<Key<'db>> = self.bodies.borrow().keys().filter(|k| touched.contains(&self.owner(k))).copied().collect();
        // Un corps modifié entraîne ses closures et ses constantes : leurs numéros n'ont plus le même sens.
        let mut changed: HashSet<InferBodyId<'db>> = HashSet::new();
        let mut resigned: HashSet<FunctionId> = HashSet::new();
        for k in keys.iter().filter(|k| matches!(k, Key::Item(_))) {
            let o = self.owner(k);
            let Some(old) = self.bodies.borrow_mut().remove(k) else { continue };
            let new = self.body(*k);
            if let InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f)) = o
                && let (Ok(a), Ok(b)) = (&*old, &*new) && (a.args != b.args || a.locals[..=a.args] != b.locals[..=b.args]) { resigned.insert(f); }
            if *old != *new { changed.insert(o); }
        }
        for k in keys.iter().filter(|k| !matches!(k, Key::Item(_))) {
            if changed.contains(&self.owner(k)) { continue; }
            let old = self.bodies.borrow_mut().remove(k);
            if old.is_some_and(|old| *old != *self.body(*k)) { changed.insert(self.owner(k)); }
        }
        self.bodies.borrow_mut().retain(|k, _| matches!(k, Key::Item(_)) || !changed.contains(&self.owner(k)));
        for o in &changed {
            match *o {
                InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f)) => {
                    let s = FunctionSignature::of(self.cx.db, f);
                    r.changed.push(s.name.as_str().to_owned());
                    // Une fonction peut servir à calculer une constante, ou cacher un type `impl Trait`.
                    r.wide |= s.is_const() || self.returns_opaque(f);
                }
                InferBodyId::DefWithBodyId(DefWithBodyId::StaticId(s)) => {
                    let name = StaticSignature::of(self.cx.db, s).name.as_str().to_owned();
                    if self.constants.borrow().contains_key(&Inst::Static(s)) { r.warnings.push(format!("la nouvelle valeur initiale de {name} attend un redémarrage")); }
                }
                _ => r.wide = true,
            }
        }
        // Un type qui dépend d'une constante ou d'un `impl` peut avoir bougé sans que sa définition change.
        if r.wide {
            let local = |d: Def<'db>| self.in_workspace(d);
            let old: Vec<_> = self.cx.layouts.borrow().iter().filter(|(t, _)| self.mentions(**t, &local)).map(|(t, l)| (*t, *l)).collect();
            for (t, _) in &old { self.cx.layouts.borrow_mut().remove(t); }
            for (t, l) in old {
                if self.mentions(t, &|d| matches!(d, Def::Closure(o) if changed.contains(&o))) { continue; }
                if self.cx.layout(t).is_ok_and(|n| n != l) { r.restart = Some(format!("la disposition de {t:?} a changé")); return r; }
            }
        }
        // Les valeurs de closures existantes gardent l'ancien code : le nouveau prend de nouvelles cases.
        let retire = |d: Def<'db>| match d { Def::Closure(o) => changed.contains(&o), Def::Fn(f) => resigned.contains(&f), Def::Other(_) => false };
        let workspace = |d: Def<'db>| self.in_workspace(d);
        let mut again = vec![];
        {
            let mut entries = self.entries.borrow_mut();
            let mut gone = vec![];
            for (i, e) in entries.iter() {
                if self.inst_mentions(i, &retire) { gone.push(*i); continue; }
                let hit = matches!(i, Inst::Fn(f, _) if changed.contains(&InferBodyId::from(*f)));
                if hit || r.wide && self.inst_mentions(i, &workspace) {
                    if let Some(c) = e.code.take() { c.stale.set(true); if hit { again.push(*e); } }
                } else if r.wide && let Some(c) = e.code.get() { c.forget_targets(); }
            }
            for i in gone { if let Some(e) = entries.remove(&i) && let Some(c) = e.code.get() { c.stale.set(true); } }
        }
        self.constants.borrow_mut().retain(|i, _| !(self.inst_mentions(i, &retire) || r.wide && !matches!(i, Inst::Static(_)) && self.inst_mentions(i, &workspace)));
        self.vtables.borrow_mut().retain(|t, _| !self.mentions(*t, &retire));
        self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &retire));
        let moved: HashSet<_> = touched.iter().copied().collect();
        self.move_locations(&moved, &changed);
        r.times[1] = start.elapsed();

        // Traduire tout de suite montre les erreurs sans attendre le prochain appel.
        let start = Instant::now();
        for e in again {
            match self.code(e) { Ok(_) => {} Err(m) => r.broken.push((self.name(&e.inst), m)) }
        }
        r.broken.sort();
        r.broken.dedup();
        r.changed.sort();
        r.times[2] = start.elapsed();
        r
    }
    fn returns_opaque(&self, f: FunctionId) -> bool {
        let t = self.cx.db.callable_item_signature(CallableDefId::FunctionId(f)).instantiate_identity().skip_norm_wip().skip_binder().output();
        struct Opaque;
        impl<'db> TypeVisitor<DbInterner<'db>> for Opaque {
            type Result = ControlFlow<()>;
            fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> { if matches!(t.kind(), TyKind::Alias(a) if matches!(a.kind, rustc_type_ir::AliasTyKind::Opaque { .. })) { ControlFlow::Break(()) } else { t.super_visit_with(self) } }
        }
        t.visit_with(&mut Opaque).is_break()
    }
}

#[cfg(test)]
mod tests {
    use super::{shape, syntax_error};
    #[test]
    fn scope_of_a_change() {
        let base = shape("struct S { a: u8 } const N: u8 = 1; fn f() -> u8 { 1 } impl Clone for S { fn clone(&self) -> S { S { a: 0 } } } static X: u8 = 3;");
        let same = |t: &str| { let s = shape(t); (s.types == base.types, s.rest == base.rest) };
        assert_eq!(same("struct S { a: u8 } const N: u8 = 1; fn f() -> u16 { 2 } fn g() {} impl Clone for S { fn clone(&self) -> S { S { a: 1 } } } static X: u8 = 4; // fin"), (true, true));
        assert_eq!(same("struct S { a: u8 } const N: u8 = 2; fn f() -> u8 { 1 } impl Clone for S { fn clone(&self) -> S { S { a: 0 } } } static X: u8 = 3;"), (true, false));
        assert_eq!(same("struct S { a: u16 } const N: u8 = 1; fn f() -> u8 { 1 } impl Clone for S { fn clone(&self) -> S { S { a: 0 } } } static X: u8 = 3;"), (false, true));
        assert_eq!(syntax_error("fn f() {\n let x = ;\n}").map(|e| e.0), Some(2));
    }
}
