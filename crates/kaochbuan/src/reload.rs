//! Rechargement à chaud : applique des fichiers modifiés à une machine en marche.
//!
//! rust-analyzer met sa base à jour, puis on compare l'IL des corps du workspace déjà traduits. Seuls ceux qui
//! diffèrent changent : leur case de la table est vidée, et le prochain appel prend le nouveau code.
use std::{cell::Cell, collections::{BTreeMap, HashMap, HashSet}, ops::ControlFlow, panic::{AssertUnwindSafe, catch_unwind}, sync::{Once, atomic::{AtomicUsize, Ordering::Relaxed}}, time::{Duration, Instant}};

use base_db::{SourceDatabase, SourceRoot};
use hir_def::{AdtId, CallableDefId, DefWithBodyId, ExpressionStoreOwnerId, FunctionId, HasModule, ItemContainerId, Lookup, ModuleId, expr_store, nameres::crate_def_map, signatures::{FunctionSignature, StaticSignature}};
use hir_expand::{HirFileId, MacroCallKind};
use hir_ty::{InferBodyId, InferenceResult, db::InternedCoroutineId, next_solver::{DbInterner, Ty, TyKind}};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use rustc_type_ir::{TypeSuperVisitable, TypeVisitable, TypeVisitor, inherent::IntoKind};
use syntax::{AstNode, Edition, SourceFile, SyntaxNode, WalkEvent, ast::{self, HasName}};

use crate::{code::{Code, Entry, Op}, interp::{Key, Machine}, il::{Body, Callee, Inst, Term}};

/// Modification d'un fichier source.
pub struct Edit {
    pub file: vfs::FileId,
    /// `None` : le fichier n'existe plus.
    pub text: Option<String>,
    /// Pour un fichier que rust-analyzer ne connaît pas encore : son chemin, et un fichier du même paquet.
    pub new: Option<(vfs::VfsPath, vfs::FileId)>,
}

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
    /// Fonctions qui n'existent plus.
    pub gone: Vec<FunctionId>,
    /// Seuls des fichiers qu'aucun `mod` ne référence ont changé.
    pub idle: bool,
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
pub enum Def<'db> { Fn(FunctionId), Closure(InferBodyId<'db>), /// Futur d'un corps `async`, et son type.
    Future(InferBodyId<'db>, Ty<'db>), Item(InferBodyId<'db>), Type(AdtId) }
fn def_of<'db>(m: &Machine<'db>, t: Ty<'db>) -> Option<Def<'db>> {
    let db = m.cx.db;
    Some(match t.kind() {
        TyKind::Adt(a, _) => Def::Type(a.def_id()),
        TyKind::FnDef(d, _) => match d.0 { CallableDefId::FunctionId(f) => Def::Fn(f), CallableDefId::StructId(s) => Def::Type(s.into()), CallableDefId::EnumVariantId(v) => Def::Type(v.lookup(db).parent.into()) },
        TyKind::Closure(c, _) => Def::Closure(c.0.loc(db).owner),
        TyKind::CoroutineClosure(c, _) => Def::Closure(c.0.loc(db).owner),
        TyKind::Coroutine(c, _) => Def::Future(c.0.loc(db).owner, t),
        _ => return None,
    })
}
struct Find<'a, 'db> { m: &'a Machine<'db>, hit: &'a dyn Fn(Def<'db>) -> bool }
impl<'db> TypeVisitor<DbInterner<'db>> for Find<'_, 'db> {
    type Result = ControlFlow<()>;
    fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
        let hit = def_of(self.m, t).is_some_and(self.hit);
        if hit { ControlFlow::Break(()) } else { t.super_visit_with(self) }
    }
}
/// Où un corps est défini : son module, et les éléments de syntaxe qui l'entourent, lui compris.
struct Place { krate: base_db::Crate, module: ModuleId, nodes: Vec<(HirFileId, span::ErasedFileAstId)> }

/// Corps et types du workspace dont la machine parle, et ce qui a déjà été parcouru pour les trouver : d'un
/// rechargement à l'autre, seul ce qui est nouveau est examiné.
#[derive(Default)]
pub struct Known<'db> {
    bodies: HashMap<InferBodyId<'db>, Place>,
    types: HashMap<AdtId, Place>,
    seen: HashSet<InferBodyId<'db>>,
    seen_adts: HashSet<AdtId>,
    seen_types: HashSet<Ty<'db>>,
    seen_insts: HashSet<Inst<'db>>,
}
/// Parcourt les types une seule fois chacun.
struct Note<'a, 'db> { m: &'a Machine<'db>, k: &'a mut Known<'db> }
impl<'db> Note<'_, 'db> {
    fn note(&mut self, d: Def<'db>) {
        let m = self.m;
        let o = match d {
            Def::Fn(f) => f.into(),
            Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => o,
            Def::Type(a) => {
                if self.k.seen_adts.insert(a) && m.in_workspace(Def::Type(a)) { let p = m.type_place(a); self.k.types.insert(a, p); }
                return;
            }
        };
        if self.k.seen.insert(o) && m.is_local(owner_crate(m, o)) && let Some(p) = m.place(o) { self.k.bodies.insert(o, p); }
    }
    fn inst(&mut self, i: &Inst<'db>) {
        if !self.k.seen_insts.insert(*i) { return; }
        match *i {
            Inst::Fn(f, a) => { self.note(Def::Fn(f)); let _ = a.visit_with(self); }
            Inst::Closure(c, a) => { self.note(Def::Closure(c.loc(self.m.cx.db).owner)); let _ = a.visit_with(self); }
            Inst::Poll(c, _, a) => { self.note(Def::Closure(c.loc(self.m.cx.db).owner)); let _ = a.visit_with(self); }
            Inst::Const(c, a) => { self.note(Def::Item(c.into())); let _ = a.visit_with(self); }
            Inst::Static(s) => self.note(Def::Item(s.into())),
            Inst::Inline(o, _, _, a) => { self.note(Def::Closure(o)); let _ = a.visit_with(self); }
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) => { let _ = self.visit_ty(t); }
            Inst::CallShim { self_ty, args, ret, .. } => for t in [self_ty, args, ret] { let _ = self.visit_ty(t); },
            Inst::Derive(_, _, t, a) => { let _ = self.visit_ty(t); let _ = a.visit_with(self); }
            Inst::StartPanic => {}
        }
    }
}
impl<'db> TypeVisitor<DbInterner<'db>> for Note<'_, 'db> {
    type Result = ControlFlow<()>;
    fn visit_ty(&mut self, t: Ty<'db>) -> ControlFlow<()> {
        if !self.k.seen_types.insert(t) { return ControlFlow::Continue(()); }
        if let Some(d) = def_of(self.m, t) { self.note(d); }
        t.super_visit_with(self)
    }
}

thread_local!(static QUIET: Cell<bool> = const { Cell::new(false) });
/// Exécute `f`, faux si elle panique, sans rien afficher.
fn holds(f: impl FnOnce()) -> bool {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| { let old = std::panic::take_hook(); std::panic::set_hook(Box::new(move |i| if !QUIET.get() { old(i) })); });
    QUIET.set(true);
    let r = catch_unwind(AssertUnwindSafe(f)).is_ok();
    QUIET.set(false);
    r
}
/// Fait revérifier ces corps par rust-analyzer sur plusieurs threads. Quand la liste des éléments d'une crate
/// change, il réanalyse tous ses corps : c'est l'essentiel du délai. Les résultats restent dans la base commune.
fn analyse(db: &RootDatabase, bodies: Vec<InferBodyId<'_>>) {
    struct Share<T>(T);
    // Des identifiants, et une poignée de la base par thread : rust-analyzer est prévu pour.
    unsafe impl<T> Send for Share<T> {}
    unsafe impl<T> Sync for Share<T> {}
    let (bodies, next) = (Share(bodies), AtomicUsize::new(0));
    let n = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8).min(bodies.0.len() / 16);
    std::thread::scope(|s| for _ in 0..n {
        let (db, bodies, next) = (Share(db.clone()), &bodies, &next);
        std::thread::Builder::new().name("analyse".into()).stack_size(256 << 20).spawn_scoped(s, move || {
            let db = db;
            let db = &db.0;
            hir_ty::attach_db(db, || while let Some(o) = bodies.0.get(next.fetch_add(1, Relaxed)) {
                // La durée de vie d'un identifiant est celle de la base, que toutes les poignées partagent.
                let o: InferBodyId<'_> = unsafe { std::mem::transmute(*o) };
                expr_store::ExpressionStore::of(db, o.expression_store_owner(db));
                InferenceResult::of(db, o);
            });
        }).expect("thread d'analyse");
    });
}
fn owner_crate(m: &Machine<'_>, o: InferBodyId<'_>) -> base_db::Crate { o.expression_store_owner(m.cx.db).krate(m.cx.db) }

impl<'db> Machine<'db> {
    fn is_local(&self, k: base_db::Crate) -> bool { k.data(self.cx.db).origin.is_local() }
    fn mentions(&self, t: impl TypeVisitable<DbInterner<'db>>, hit: &dyn Fn(Def<'db>) -> bool) -> bool { t.visit_with(&mut Find { m: self, hit }).is_break() }
    fn inst_mentions(&self, i: &Inst<'db>, hit: &dyn Fn(Def<'db>) -> bool) -> bool {
        match *i {
            Inst::Fn(f, a) => hit(Def::Fn(f)) || self.mentions(a, hit),
            Inst::Closure(c, a) => hit(Def::Closure(c.loc(self.cx.db).owner)) || self.mentions(a, hit),
            Inst::Poll(c, _, a) => hit(Def::Closure(c.loc(self.cx.db).owner)) || self.mentions(a, hit),
            Inst::Const(c, a) => hit(Def::Item(c.into())) || self.mentions(a, hit),
            Inst::Static(s) => hit(Def::Item(s.into())),
            Inst::Inline(o, _, _, a) => hit(Def::Closure(o)) || self.mentions(a, hit),
            Inst::Drop(t) | Inst::Ctor(_, t) | Inst::ClosurePtr(t) => self.mentions(t, hit),
            Inst::CallShim { self_ty, args, ret, .. } => self.mentions(self_ty, hit) || self.mentions(args, hit) || self.mentions(ret, hit),
            Inst::Derive(_, _, t, a) => self.mentions(t, hit) || self.mentions(a, hit),
            Inst::StartPanic => false,
        }
    }
    fn in_workspace(&self, d: Def<'db>) -> bool {
        self.is_local(self.def_crate(d))
    }
    fn def_crate(&self, d: Def<'db>) -> base_db::Crate {
        match d { Def::Fn(f) => f.krate(self.cx.db), Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => owner_crate(self, o), Def::Type(a) => a.module(self.cx.db).krate(self.cx.db) }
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
        let owners: HashSet<_> = self.bodies.borrow().keys().map(|k| self.owner(k)).chain(self.cx.coroutines.borrow().keys().map(|k| k.0.loc(self.cx.db).owner)).collect();
        owners.into_iter().filter(|o| self.is_local(owner_crate(self, *o))).map(|o| (o, self.stamp(o))).collect()
    }

    fn place(&self, o: InferBodyId<'db>) -> Option<Place> {
        let db = self.cx.db;
        let mut nodes = vec![];
        let def = match o { InferBodyId::DefWithBodyId(d) => d, InferBodyId::AnonConstId(a) => match a.loc(db).owner { ExpressionStoreOwnerId::Body(d) => d, _ => return None } };
        let container = match def {
            DefWithBodyId::FunctionId(f) => { let l = f.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); l.container }
            DefWithBodyId::ConstId(c) => { let l = c.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); l.container }
            DefWithBodyId::StaticId(s) => { let l = s.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); l.container }
            DefWithBodyId::VariantId(v) => { let l = v.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); ItemContainerId::ModuleId(l.parent.lookup(db).container) }
        };
        let module = match container {
            ItemContainerId::ModuleId(m) => m,
            ItemContainerId::ImplId(i) => { let l = i.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); l.container }
            ItemContainerId::TraitId(t) => { let l = t.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); l.container }
            ItemContainerId::ExternBlockId(e) => { let l = e.lookup(db); nodes.push((l.id.file_id, l.id.value.erase())); l.container }
        };
        Some(self.around(module, nodes))
    }
    fn type_place(&self, a: AdtId) -> Place {
        let db = self.cx.db;
        let (m, n) = match a {
            AdtId::StructId(s) => { let l = s.lookup(db); (l.container, (l.id.file_id, l.id.value.erase())) }
            AdtId::EnumId(s) => { let l = s.lookup(db); (l.container, (l.id.file_id, l.id.value.erase())) }
            AdtId::UnionId(s) => { let l = s.lookup(db); (l.container, (l.id.file_id, l.id.value.erase())) }
        };
        self.around(m, vec![n])
    }
    fn around(&self, mut module: ModuleId, mut nodes: Vec<(HirFileId, span::ErasedFileAstId)>) -> Place {
        let db = self.cx.db;
        // Un élément défini dans un corps dépend aussi du bloc qui le contient.
        while let Some(b) = module.block(db) {
            let a = b.ast_id(db);
            nodes.push((a.file_id, a.value.erase()));
            module = unsafe { b.module(db).to_static() };
        }
        Place { krate: module.krate(db), module, nodes }
    }
    /// Relève ce dont la machine parle depuis la dernière fois.
    fn survey(&self) {
        let mut k = self.known.borrow_mut();
        let mut n = Note { m: self, k: &mut k };
        for i in self.entries.borrow().keys() { n.inst(i); }
        for i in self.constants.borrow().keys() { n.inst(i); }
        for t in self.vtables.borrow().keys() { let _ = n.visit_ty(*t); }
        for t in self.cx.layouts.borrow().keys() { let _ = n.visit_ty(*t); }
        for b in self.bodies.borrow().keys() { n.note(Def::Item(self.owner(b))); }
        for c in self.cx.coroutines.borrow().keys() { n.note(Def::Item(c.0.loc(self.cx.db).owner)); }
        for f in self.tracked.borrow().keys() { n.note(Def::Fn(*f)); }
        for (o, _) in self.locations.borrow().keys() { n.note(Def::Item(*o)); }
    }
    fn file_exists(&self, f: HirFileId) -> bool {
        let Some(m) = f.macro_file() else { return true };
        match &m.loc(self.cx.db).kind {
            MacroCallKind::FnLike { ast_id, .. } => self.node_exists(ast_id.file_id, ast_id.value.erase()),
            MacroCallKind::Derive { ast_id, .. } => self.node_exists(ast_id.file_id, ast_id.value.erase()),
            MacroCallKind::Attr { ast_id, .. } => self.node_exists(ast_id.file_id, ast_id.value.erase()),
        }
    }
    fn node_exists(&self, f: HirFileId, id: span::ErasedFileAstId) -> bool {
        if !self.file_exists(f) { return false; }
        let map = f.ast_id_map(self.cx.db);
        // Seule façon de poser la question : cette recherche panique si l'élément est absent.
        holds(|| { map.get_erased(id); })
    }
    /// Vrai si un `mod` mène à ce fichier.
    fn is_module(&self, f: vfs::FileId) -> bool {
        let db = self.cx.db;
        base_db::relevant_crates(db, f).iter().any(|k| crate_def_map(db, *k).modules_for_file(db, f).next().is_some())
    }

    /// Applique ces modifications. `None` : à retenter, une traduction est en cours.
    ///
    /// # Safety
    /// `db` doit être la base de cette machine, sans autre poignée ; aucun autre code ne doit s'en servir
    /// en dehors de la machine.
    pub unsafe fn reload(&self, db: *mut RootDatabase, files: &[Edit]) -> Option<Report> {
        self.alone(|| unsafe { self.reload_alone(db, files) })
    }
    /// Traduit, tant que l'ancienne source est connue, le code que les futurs de ces fichiers n'ont pas encore
    /// atteint : leur fin ou leur destruction en aura besoin après le rechargement.
    fn settle(&self, files: &[Edit]) {
        const MOST: usize = 4000;
        let mut tried: HashSet<Inst<'db>> = HashSet::new();
        let mut edited: HashMap<InferBodyId<'db>, bool> = HashMap::new();
        let mut future: HashSet<Ty<'db>> = HashSet::new();
        while tried.len() < MOST {
            let known: Vec<_> = self.cx.futures.borrow().iter().map(|(t, f)| (*t, f.clone())).collect();
            for (t, _) in &known {
                let Some(Def::Future(o, _)) = def_of(self, *t) else { continue };
                let here = *edited.entry(o).or_insert_with(|| self.place(o).is_some_and(|p| p.nodes.iter().any(|(f, _)| { let f = f.original_file(self.cx.db).file_id(self.cx.db); files.iter().any(|e| e.file == f) })));
                if here { future.insert(*t); }
            }
            if future.is_empty() { return; }
            loop {
                let hit = |d: Def<'db>| matches!(d, Def::Future(_, t) if future.contains(&t));
                let more: Vec<_> = known.iter().filter(|(t, f)| !future.contains(t) && (self.mentions(*t, &hit) || f.iter().any(|f| self.mentions(*f, &hit)))).map(|p| p.0).collect();
                if more.is_empty() { break; }
                future.extend(more);
            }
            let hit = |d: Def<'db>| matches!(d, Def::Future(_, t) if future.contains(&t));
            let polls: HashSet<_> = future.iter().filter_map(|t| crate::coroutine::of(*t)).collect();
            let waiting: Vec<_> = self.entries.borrow().iter().filter(|(i, e)| e.code.get().is_none() && !tried.contains(*i)).map(|(i, e)| (*i, *e)).collect();
            let todo: Vec<_> = waiting.into_iter().filter(|(i, _)| self.inst_mentions(i, &hit) || match *i {
                Inst::Poll(c, m, a) => polls.contains(&(c, m, a)),
                Inst::Fn(f, a) => self.returns_opaque(f) && self.mentions(self.output(f, a), &hit),
                _ => false,
            }).collect();
            if todo.is_empty() { return; }
            // Une erreur ne concerne que le code qui l'atteindrait.
            for (i, e) in todo { tried.insert(i); let _ = self.code(e); }
        }
    }
    fn output(&self, f: FunctionId, a: hir_ty::next_solver::GenericArgs<'db>) -> Ty<'db> {
        self.cx.norm(self.cx.db.callable_item_signature(CallableDefId::FunctionId(f)).instantiate(self.cx.it(), a).skip_norm_wip().skip_binder().output())
    }
    /// Rend au système la mémoire de l'analyse qui ne sert plus. rust-analyzer n'oublie ses résultats en trop qu'à
    /// la modification suivante : on lui en simule une. Faux si une traduction est en cours : à retenter.
    ///
    /// # Safety
    /// Comme `reload`.
    pub unsafe fn tidy(&self, db: *mut RootDatabase) -> bool {
        let done = self.alone(|| unsafe { salsa::Database::synthetic_write(&mut *db, salsa::Durability::LOW); self.version.set(self.version.get() + 1); self.cx.refresh(); }).is_some();
        if done { unsafe { libc::malloc_trim(0); } }
        done
    }
    unsafe fn reload_alone(&self, db: *mut RootDatabase, files: &[Edit]) -> Report {
        let mut r = Report::default();
        let start = Instant::now();
        self.settle(files);
        let before = self.stamps();
        self.survey();
        let mut change = ChangeWithProcMacros::default();
        // Fichiers ajoutés ou retirés, et si un `mod` y menait.
        let mut moved = vec![];
        r.idle = true;
        for Edit { file: f, text, new } in files {
            if new.is_some() || text.is_none() {
                let used = new.is_none() && self.is_module(*f);
                moved.push((*f, used));
                unsafe { self.set_root(db, *f, new.as_ref()); }
                if new.is_some() || !used { change.change_file(*f, text.as_ref().map(|t| crate::project::fix(self.cx.db, *f, t).unwrap_or_else(|| t.clone()))); continue; }
            }
            r.idle = false;
            let text = text.as_deref().unwrap_or_default();
            let (old, new) = (shape(self.cx.db.file_text(*f).text(self.cx.db)), shape(text));
            for (name, def) in &old.types {
                if new.types.get(name) != Some(def) { r.restart = Some(format!("le type {name} a changé")); }
            }
            r.wide |= old.rest != new.rest;
            // Le code compilé d'une dépendance native ne se remplace pas.
            if let Some(b) = &self.bridge && base_db::relevant_crates(self.cx.db, *f).iter().any(|k| b.runs(*k)) { r.restart = Some("une dépendance exécutée en natif a changé".into()); }
            change.change_file(*f, Some(crate::project::fix(self.cx.db, *f, text).unwrap_or_else(|| text.to_owned())));
        }
        // Les autres threads attendent le verrou, hors de toute requête : la base est à nous.
        unsafe { (*db).apply_change(change); }
        r.times[0] = start.elapsed();
        if r.restart.is_some() { return r; }
        for (f, used) in moved {
            if used || self.is_module(f) { r.wide = true; r.idle = false; }
            else if files.iter().any(|e| e.file == f && e.text.is_some()) {
                let path = files.iter().find_map(|e| if e.file == f { e.new.as_ref() } else { None }).map(|n| n.0.to_string()).unwrap_or_default();
                r.warnings.push(format!("aucun `mod` ne mène à {path}"));
            }
        }
        self.version.set(self.version.get() + 1);
        self.cx.refresh();
        // Corps disparus : interroger rust-analyzer à leur sujet le ferait paniquer. Une dépendance ne perd rien, et le
        // vérifier referait l'arbre de tous ses fichiers.
        let mut modules: HashMap<base_db::Crate, HashSet<ModuleId>> = HashMap::new();
        let mut nodes: HashMap<(HirFileId, span::ErasedFileAstId), bool> = HashMap::new();
        let mut lost = |p: &Place| self.is_local(p.krate) && (!modules.entry(p.krate).or_insert_with(|| crate_def_map(self.cx.db, p.krate).modules().map(|m| m.0).collect()).contains(&p.module) || !p.nodes.iter().rev().all(|n| *nodes.entry(*n).or_insert_with(|| self.node_exists(n.0, n.1))));
        let mut known = self.known.borrow_mut();
        if known.types.values().any(&mut lost) { r.restart = Some("un type utilisé a disparu".into()); return r; }
        let gone: HashSet<InferBodyId<'db>> = known.bodies.iter().filter(|(_, p)| lost(p)).map(|p| *p.0).collect();
        // S'ils reviennent, ils seront à relever de nouveau.
        if !gone.is_empty() {
            known.bodies.retain(|o, _| !gone.contains(o));
            known.seen.retain(|o| !gone.contains(o));
            known.seen_types.clear();
            known.seen_insts.clear();
        }
        drop(known);
        r.gone = gone.iter().filter_map(|o| match o { InferBodyId::DefWithBodyId(DefWithBodyId::FunctionId(f)) => Some(*f), _ => None }).collect();
        self.bodies.borrow_mut().retain(|k, _| !gone.contains(&self.owner(k)));
        let body_of = |c: &InternedCoroutineId<'db>| c.loc(self.cx.db).owner;
        self.cx.coroutines.borrow_mut().retain(|k, _| !gone.contains(&body_of(&k.0)));
        self.tracked.borrow_mut().retain(|f, _| !gone.contains(&InferBodyId::from(*f)));
        self.tracked.borrow_mut().retain(|f, _| !self.is_local(f.krate(self.cx.db)));

        // Corps recalculés, puis ceux dont l'IL diffère vraiment.
        let start = Instant::now();
        unsafe { analyse(&*db, before.keys().filter(|o| !gone.contains(o)).copied().collect()); }
        let touched: HashSet<InferBodyId<'db>> = before.iter().filter(|(o, s)| !gone.contains(o) && self.stamp(**o) != **s).map(|(o, _)| *o).collect();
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
        let futures: Vec<_> = self.cx.coroutines.borrow().keys().filter(|k| touched.contains(&body_of(&k.0))).copied().collect();
        for k in futures {
            let o = body_of(&k.0);
            if changed.contains(&o) { continue; }
            let old = self.cx.coroutines.borrow_mut().remove(&k);
            if old.is_some_and(|old| old != self.cx.coroutine(k.0, k.1)) { changed.insert(o); }
        }
        self.bodies.borrow_mut().retain(|k, _| matches!(k, Key::Item(_)) || !changed.contains(&self.owner(k)));
        self.cx.coroutines.borrow_mut().retain(|k, _| !changed.contains(&body_of(&k.0)));
        // Un futur contient ceux qu'il attend : si l'un d'eux change, sa disposition n'est plus la même.
        let mut dead: HashSet<Ty<'db>> = HashSet::new();
        let base = |d: &Def<'db>| match d { Def::Closure(o) | Def::Future(o, _) => changed.contains(o) || gone.contains(o), Def::Fn(f) => resigned.contains(f) || gone.contains(&InferBodyId::from(*f)), Def::Item(o) => gone.contains(o), Def::Type(_) => false };
        let known: Vec<_> = self.cx.futures.borrow().iter().map(|(t, f)| (*t, f.clone())).collect();
        loop {
            let hit = |d: Def<'db>| base(&d) || matches!(d, Def::Future(_, t) if dead.contains(&t));
            let more: Vec<_> = known.iter().filter(|(t, f)| !dead.contains(t) && (self.mentions(*t, &hit) || f.iter().any(|f| self.mentions(*f, &hit)))).map(|p| p.0).collect();
            if more.is_empty() { break; }
            dead.extend(more);
        }
        self.cx.futures.borrow_mut().retain(|t, _| !r.wide && !dead.contains(t));
        if !dead.is_empty() {
            // rust-analyzer a parfois remplacé `impl Future` par le futur lui-même, dont le numéro a changé.
            let hit = |d: Def<'db>| base(&d);
            let stale = |b: &Body<'db>| b.locals.iter().any(|t| self.mentions(*t, &hit)) || b.blocks.iter().any(|b| matches!(&b.term, Term::Call { func: Callee::Fn(_, a), .. } if self.mentions(*a, &hit)));
            let mine = |o: InferBodyId<'db>| self.is_local(owner_crate(self, o));
            self.bodies.borrow_mut().retain(|k, b| !(mine(self.owner(k)) && b.as_ref().as_ref().is_ok_and(stale)));
            self.cx.coroutines.borrow_mut().retain(|k, c| !(mine(body_of(&k.0)) && c.as_ref().is_ok_and(|c| stale(&c.poll) || stale(&c.drop) || c.fields.iter().any(|t| self.mentions(*t, &hit)))));
        }
        // Les futurs restants doivent rester connus : le prochain rechargement partira d'eux.
        if r.wide { for (t, _) in known.iter().filter(|k| !dead.contains(&k.0)) { let _ = self.cx.future(*t); } }
        let polls: HashSet<_> = dead.iter().filter_map(|t| crate::coroutine::of(*t)).collect();
        let polled = |i: &Inst<'db>| matches!(*i, Inst::Poll(c, m, a) if polls.contains(&(c, m, a)));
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
        if r.wide { self.epoch.set(self.epoch.get() + 1); }
        // Un type qui dépend d'une constante ou d'un `impl` peut avoir bougé sans que sa définition change.
        if r.wide {
            let lost = |d: Def<'db>| match d { Def::Fn(f) => gone.contains(&InferBodyId::from(f)), Def::Closure(o) | Def::Future(o, _) | Def::Item(o) => gone.contains(&o), Def::Type(_) => false };
            self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
            let local = |d: Def<'db>| self.in_workspace(d);
            let old: Vec<_> = self.cx.layouts.borrow().iter().filter(|(t, _)| self.mentions(**t, &local)).map(|(t, l)| (*t, *l)).collect();
            for (t, _) in &old { self.cx.layouts.borrow_mut().remove(t); }
            for (t, l) in old {
                if self.mentions(t, &|d| matches!(d, Def::Closure(o) | Def::Future(o, _) if changed.contains(&o)) || matches!(d, Def::Future(_, t) if dead.contains(&t))) { continue; }
                if self.cx.layout(t).is_ok_and(|n| n != l) { r.restart = Some(format!("la disposition de {t:?} a changé")); return r; }
            }
        }
        // Les valeurs de closures existantes gardent l'ancien code : le nouveau prend de nouvelles cases.
        let retire = |d: Def<'db>| base(&d) || matches!(d, Def::Future(_, t) if dead.contains(&t));
        let ended = |d: Def<'db>| matches!(d, Def::Future(o, t) if dead.contains(&t) || changed.contains(&o) || gone.contains(&o));
        let workspace = |d: Def<'db>| self.in_workspace(d);
        let (mut again, mut renewed) = (vec![], vec![]);
        {
            let mut entries = self.entries.borrow_mut();
            let mut out = vec![];
            for (i, e) in entries.iter() {
                // Les futurs existants ont une place pour l'ancien résultat de cette fonction : elle reste la leur.
                let gives = !dead.is_empty() && match (e.gives.get(), i) {
                    (Some(t), _) => self.mentions(t, &ended),
                    (None, Inst::Fn(f, a)) if e.code.get().is_none() && self.returns_opaque(*f) => {
                        self.mentions(self.output(*f, *a), &ended)
                    }
                    _ => false,
                };
                if gives || polled(i) || self.inst_mentions(i, &retire) { out.push(*i); continue; }
                let hit = matches!(i, Inst::Fn(f, _) if changed.contains(&InferBodyId::from(*f)));
                if hit || r.wide && self.inst_mentions(i, &workspace) {
                    if let Some(c) = e.code.replace(None) { c.stale.set(true); if hit { again.push(*e); } }
                } else if r.wide && let Some(c) = e.code.get() {
                    c.forget_targets();
                    // Le code machine contient ses cibles virtuelles : les prochains appels en auront un neuf.
                    if c.heads.len() + c.addr.get() != 0 && c.ops.iter().any(|o| matches!(o, Op::CallDyn(_))) { e.code.set(None); c.stale.set(true); }
                }
            }
            let mut old = HashMap::new();
            for i in out {
                let Some(e) = entries.remove(&i) else { continue };
                old.insert(i, e);
                if let Inst::Poll(c, ..) = i && e.code.get().is_some() && changed.contains(&body_of(&c)) { r.warnings.push(format!("les futurs déjà créés gardent l'ancien code de {}", self.owner_name(body_of(&c)))); }
                if matches!(i, Inst::Fn(f, _) if changed.contains(&InferBodyId::from(f)) && !resigned.contains(&f)) { renewed.push(i); }
                match e.code.get() {
                    Some(c) => c.stale.set(true),
                    // Jamais traduite, et sa source n'existe plus : l'ancien code peut encore l'appeler.
                    None if matches!(i, Inst::Fn(f, _) if gone.contains(&InferBodyId::from(f))) => e.code.set(Some(Box::leak(Box::new(Code::trap("{fonction supprimée}".into(), "fonction supprimée".into()))))),
                    // Traduite maintenant, elle croirait que le futur a sa nouvelle disposition.
                    None if !dead.is_empty() && (e.gives.get().is_some() || polled(&i) || self.inst_mentions(&i, &ended) || matches!(i, Inst::Fn(f, _) if self.returns_opaque(f))) => e.code.set(Some(self.outdated(e))),
                    None => {}
                }
            }
            // Un ancien `dyn` garde ses anciennes méthodes.
            let old = std::rc::Rc::new(old);
            for (t, v) in self.vtables.borrow().iter() { if self.mentions(*t, &retire) { unsafe { (**v).old.set(Some(Box::leak(Box::new(old.clone())))); } } }
        }
        again.extend(renewed.into_iter().map(|i| self.entry(i)));
        self.constants.borrow_mut().retain(|i, _| !(self.inst_mentions(i, &retire) || r.wide && !matches!(i, Inst::Static(_)) && self.inst_mentions(i, &workspace)));
        self.vtables.borrow_mut().retain(|t, _| !self.mentions(*t, &retire));
        self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &retire));
        let moved: HashSet<_> = touched.union(&gone).copied().collect();
        self.move_locations(&moved, &changed.union(&gone).copied().collect());
        r.times[1] = start.elapsed();

        // Traduire tout de suite montre les erreurs sans attendre le prochain appel.
        let start = Instant::now();
        for e in again {
            match self.code(e) { Ok(_) => {} Err(m) => r.broken.push((self.name(&e.inst), m)) }
        }
        r.broken.sort();
        r.broken.dedup();
        r.warnings.sort();
        r.warnings.dedup();
        r.changed.sort();
        r.times[2] = start.elapsed();
        r
    }
    /// Passe à un autre projet chargé dans la même base. Seul reste ce qui ne dépend que des crates de `kept`, que les
    /// deux projets voient de la même façon. Aucun programme ne doit tourner.
    pub fn switch(&mut self, project: &std::path::Path, krate: base_db::Crate, kept: &HashSet<base_db::Crate>) {
        self.set_libs(Some(project));
        let (layouts, coroutines, futures) = (std::mem::take(&mut self.cx.layouts), std::mem::take(&mut self.cx.coroutines), std::mem::take(&mut self.cx.futures));
        self.cx = crate::ty::Cx::new(self.cx.db, crate::ty::Cx::env_empty(krate), false);
        (self.cx.layouts, self.cx.coroutines, self.cx.futures) = (layouts, coroutines, futures);
        self.version.set(self.version.get() + 1);
        self.epoch.set(self.epoch.get() + 1);
        // Un module absent du nouveau projet n'a même plus de crate : ce qu'il définissait est perdu.
        let keeps = |k: &mut dyn FnMut() -> base_db::Crate| { let mut found = None; holds(|| found = Some(k())); found.is_some_and(|k| kept.contains(&k)) };
        let lost = |d: Def<'db>| { let mut d = Some(d); !keeps(&mut || self.def_crate(d.take().unwrap())) };
        *self.known.borrow_mut() = Default::default();
        self.tracked.borrow_mut().clear();
        self.bodies.borrow_mut().retain(|k, _| keeps(&mut || owner_crate(self, self.owner(k))));
        self.locations.borrow_mut().retain(|(o, _), _| keeps(&mut || owner_crate(self, *o)));
        self.entries.borrow_mut().retain(|i, _| !self.inst_mentions(i, &lost));
        self.constants.borrow_mut().retain(|i, _| !self.inst_mentions(i, &lost));
        self.vtables.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
        self.cx.layouts.borrow_mut().retain(|t, _| !self.mentions(*t, &lost));
        self.cx.coroutines.borrow_mut().retain(|k, _| keeps(&mut || owner_crate(self, k.0.loc(self.cx.db).owner)));
        // Un rechargement cherche ici quels futurs en contiennent d'autres : ceux dont la disposition reste doivent rester.
        self.cx.futures.borrow_mut().retain(|t, f| !self.mentions(*t, &lost) && !f.iter().any(|f| self.mentions(*f, &lost)));
    }
    /// Reconnaît une fonction d'un processus à l'autre, quels que soient ses paramètres génériques. `None` pour ce que
    /// le compilateur ajoute, qui suit le reste.
    fn footprint(&self, i: &Inst<'db>) -> Option<u64> {
        let db = self.cx.db;
        let o = match *i { Inst::Fn(f, _) => InferBodyId::from(f), Inst::Closure(c, _) => c.loc(db).owner, Inst::Poll(c, ..) => c.loc(db).owner, _ => return None };
        let (file, id) = *self.place(o)?.nodes.first()?;
        let file = file.original_file(db).file_id(db);
        let path = db.source_root(db.file_source_root(file).source_root_id(db)).source_root(db).path_for_file(&file)?.to_string();
        Some(crate::project::digest(format!("{path} {}", id.into_raw()).as_bytes()))
    }
    /// Fonctions traduites, donc appelées au moins une fois ou préparées, pour `prepare`.
    pub fn used(&self) -> Vec<u64> {
        self.locked(|| {
            let mut v: Vec<u64> = self.entries.borrow().values().filter(|e| e.code.get().is_some()).filter_map(|e| self.footprint(&e.inst)).collect();
            v.sort();
            v.dedup();
            v
        })
    }
    /// Change de projet pour les bibliothèques C.
    pub fn set_libs(&mut self, project: Option<&std::path::Path>) { self.libs = project.map(crate::libs::Libs::of).unwrap_or_default(); }
    /// Traduit d'avance les fonctions de `wanted`, pendant environ `budget`. Vrai quand il ne reste rien.
    /// N'exécute que des constantes. `tried` : ce qui a déjà été vu, y compris les échecs, qui seront retentés à l'appel.
    pub fn prepare(&self, main: FunctionId, budget: std::time::Duration, wanted: &HashSet<u64>, tried: &mut HashSet<usize>) -> bool {
        let end = Instant::now() + budget;
        self.preparing.set(true);
        let done = self.locked(|| {
            let start = crate::find::function(self.cx.db, base_db::LangCrateOrigin::Std, &["rt", "lang_start"]);
            if let Some(f) = start {
                let ret = self.cx.norm(self.cx.open(self.cx.db.callable_item_signature(CallableDefId::FunctionId(main)).instantiate_identity().skip_norm_wip()).output());
                self.entry(Inst::Fn(main, hir_ty::next_solver::GenericArgs::empty()));
                self.entry(Inst::Fn(f, hir_ty::next_solver::GenericArgs::new_from_slice(&[ret.into()])));
            }
            loop {
                let todo: Vec<_> = self.entries.borrow().values().copied().filter(|e| e.code.get().is_none() && !tried.contains(&(*e as *const _ as usize))).collect();
                if todo.is_empty() { return true; }
                for e in todo {
                    if Instant::now() > end { return false; }
                    tried.insert(e as *const _ as usize);
                    if self.footprint(&e.inst).is_some_and(|t| !wanted.contains(&t)) { continue; }
                    let _ = self.code(e);
                }
            }
        });
        self.preparing.set(false);
        done
    }
    /// Ajoute ou retire un fichier de la racine de son paquet, sans toucher aux autres racines.
    unsafe fn set_root(&self, db: *mut RootDatabase, f: vfs::FileId, new: Option<&(vfs::VfsPath, vfs::FileId)>) {
        let shared = self.cx.db;
        let id = shared.file_source_root(new.map_or(f, |n| n.1)).source_root_id(shared);
        let root = shared.source_root(id).source_root(shared).clone();
        let mut set = vfs::file_set::FileSet::default();
        for g in root.iter().filter(|g| *g != f) { if let Some(p) = root.path_for_file(&g) { set.insert(g, p.clone()); } }
        if let Some((path, _)) = new { set.insert(f, path.clone()); }
        let (root, d) = if root.is_library { (SourceRoot::new_library(set), salsa::Durability::MEDIUM) } else { (SourceRoot::new_local(set), salsa::Durability::LOW) };
        unsafe {
            if new.is_some() { (*db).set_file_source_root_with_durability(f, id, d); }
            (*db).set_source_root_with_durability(id, triomphe::Arc::new(root), d);
        }
    }
    /// Code d'une fonction jamais exécutée, dont la version connue des anciens futurs n'existe plus.
    fn outdated(&self, e: &'db Entry<'db>) -> &'db Code<'db> { Box::leak(Box::new(Code::trap(self.name(&e.inst), "cette version, attendue par un futur créé avant le rechargement, n'avait jamais été exécutée : relancer le programme".into()))) }
    /// Méthode d'un ancien `dyn` : celle qu'il avait avant le rechargement.
    pub fn old_method(&self, old: &HashMap<Inst<'db>, &'db Entry<'db>>, i: Inst<'db>) -> &'db Entry<'db> {
        if let Some(e) = old.get(&i) { return e; }
        let e: &'db Entry<'db> = Box::leak(Box::new(Entry::new(i)));
        e.code.set(Some(self.outdated(e)));
        e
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
