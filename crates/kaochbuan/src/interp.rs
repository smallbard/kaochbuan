//! La machine : table des fonctions, constantes, et boucle d'exécution sur mémoire native.
use std::{cell::{Cell, RefCell}, collections::HashMap, rc::Rc};

use base_db::Crate;
use hir_def::{DefWithBodyId, FunctionId, HasModule, Lookup, signatures::FunctionSignature};
use hir_def::hir::ExprId;
use hir_ty::{InferBodyId, db::HirDatabase, next_solver::{GenericArgs, Ty}};

use crate::{Res, sync::Thread, code::*, il::*, lower::{self, Root}, opt, shims, ty::Cx};

/// Pourquoi l'exécution s'est arrêtée.
#[derive(Debug, Clone)]
pub enum Fault { Panic(String), Error(String), /// Le programme a appelé `exit`.
    Exit(i32) }
impl From<String> for Fault { fn from(s: String) -> Fault { Fault::Error(s) } }

/// Même début que `core::panic::Location` : le nom du fichier, la ligne et la colonne.
#[repr(C)]
struct Location<'db> { file: *const u8, len: usize, line: u32, col: u32, owner: InferBodyId<'db>, expr: ExprId }
#[repr(C)]
struct Unknown { file: &'static str, line: u32, col: u32 }

/// Table virtuelle. Les méthodes sont cherchées par type concret au premier appel.
#[repr(C)]
pub struct VTable<'db> { pub drop: usize, pub size: usize, pub align: usize, pub ty: Ty<'db>,
    /// Après un rechargement qui a changé ce type : les méthodes d'avant.
    pub old: Cell<Option<&'db Old<'db>>> }
type Old<'db> = Rc<HashMap<Inst<'db>, &'db Entry<'db>>>;

pub const STACK: usize = 64 << 20;
const HOT_CALL: u32 = 50;
const HOT_LOOP: u32 = 200;
const HOT_JIT: u32 = 1000;

pub struct Machine<'db> {
    pub cx: Cx<'db>,
    pub entries: RefCell<HashMap<Inst<'db>, &'db Entry<'db>>>,
    pub bodies: RefCell<HashMap<Key<'db>, Rc<Res<Body<'db>>>>>,
    pub constants: RefCell<HashMap<Inst<'db>, *mut u8>>,
    pub vtables: RefCell<HashMap<Ty<'db>, *const VTable<'db>>>,
    bytes: RefCell<HashMap<Box<[u8]>, *const u8>>,
    /// Threads, arrêt général et verrou de traduction (voir `sync`), qui protège les tables ci-dessus.
    pub world: std::sync::Arc<crate::sync::World>,
    /// Un seul rechargement à la fois.
    pub stopping: std::sync::Mutex<()>,
    /// Clés `pthread` du programme et leur destructeur.
    pub keys: std::sync::Mutex<Vec<(libc::pthread_key_t, usize)>>,
    pointers: RefCell<crate::ffi::Pointers>,
    /// Faux avec `KAO_NO_OPT=1`, ou pour une trace complète.
    optimize: bool,
    /// Appels et tours de boucle avant d'optimiser.
    hot: (u32, u32),
    /// Le programme peut être rechargé : son code n'est pas intégré chez les appelants, et une erreur de
    /// traduction devient une panique au lieu d'arrêter la machine.
    pub live: bool,
    /// Traduit d'avance, sans les bibliothèques C : un échec ne doit pas être retenu.
    pub(crate) preparing: Cell<bool>,
    /// Symboles C cherchés en vain pendant ce temps.
    lacking: Cell<u32>,
    /// Nombre de rechargements et de ménages : chaque thread vide alors son cache du solveur.
    pub version: Cell<u32>,
    /// État initial des statiques, pour relancer `main`.
    initial: RefCell<Vec<(*mut u8, Box<[u8]>)>>,
    /// Bibliothèques C du projet.
    pub libs: crate::libs::Libs,
    /// Dépendances exécutées en natif.
    pub bridge: Option<Box<crate::bridge::Bridge<'db>>>,
    /// Thread qui exécute `main`, et nombre d'autres threads du programme.
    pub main_thread: std::sync::Mutex<Option<std::thread::ThreadId>>,
    pub threads: std::sync::atomic::AtomicUsize,
    /// Optimisations demandées, et leur durée totale.
    pub optimized: Cell<(u32, std::time::Duration)>,
    /// Appels et tours de boucle du code optimisé avant de compiler ; `KAO_NO_JIT=1` l'interdit.
    jit_after: u32,
    /// Attend chaque compilation : pour les tests.
    jit_wait: bool,
    pub compiled: Cell<u32>,
    busy: RefCell<Vec<&'db Entry<'db>>>,
    /// Constantes en cours d'évaluation.
    evaluating: RefCell<Vec<Inst<'db>>>,
    /// `KAO_TRACE=1` : écrit chaque entrée de fonction sur la sortie d'erreur.
    trace: bool,
    /// Instructions exécutées par `count`.
    ops: Cell<Option<u64>>,
    /// Change quand une méthode virtuelle peut avoir une nouvelle cible.
    pub epoch: Cell<u64>,
    /// Voir `reload`.
    pub known: RefCell<crate::reload::Known<'db>>,
    /// Positions données aux appels `#[track_caller]`, remplies à la première lecture.
    pub locations: RefCell<HashMap<(InferBodyId<'db>, ExprId), *mut u8>>,
    pub tracked: RefCell<HashMap<FunctionId, bool>>,
    /// Fonctions traduites à leur premier appel.
    pub translated: std::sync::atomic::AtomicUsize,
    /// Voir `memory`.
    pub economy: Option<crate::memory::Economy>,
}
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
pub enum Key<'db> { Item(hir_ty::InferBodyId<'db>), Closure(hir_ty::db::InternedClosureId<'db>), Inline(hir_ty::InferBodyId<'db>, hir_def::hir::ExprId, bool) }

struct Frame<'db> { code: &'db Code<'db>, base: *mut u8, sp: usize, ret: *mut u8, next: u32, unwind: u32, catch: Option<(*const u8, usize)> }

fn layout(n: usize, a: usize) -> std::alloc::Layout { std::alloc::Layout::from_size_align(n.max(1), a.max(1)).unwrap() }

impl<'db> Machine<'db> {
    pub fn new(db: &'db dyn HirDatabase, krate: Crate) -> Box<Self> {
        Box::new(Machine { cx: Cx::new(db, Cx::env_empty(krate), false), entries: Default::default(), bodies: Default::default(), libs: Default::default(), constants: Default::default(), vtables: Default::default(), bytes: Default::default(), world: Default::default(), stopping: Default::default(), keys: Default::default(), pointers: Default::default(), optimize: std::env::var_os("KAO_NO_OPT").is_none() && std::env::var_os("KAO_TRACE").is_none(), hot: (HOT_CALL, HOT_LOOP), live: false, preparing: Default::default(), lacking: Default::default(), version: Default::default(), initial: Default::default(), known: Default::default(), epoch: Default::default(), bridge: None, main_thread: Default::default(), threads: Default::default(), optimized: Default::default(), jit_after: if std::env::var_os("KAO_NO_JIT").is_some() { u32::MAX } else { HOT_JIT }, jit_wait: false, compiled: Default::default(), busy: Default::default(), evaluating: Default::default(), trace: std::env::var_os("KAO_TRACE").is_some(), ops: Cell::new(None), locations: Default::default(), tracked: Default::default(), translated: Default::default(), economy: None })
    }
    /// Optimise dès le deuxième appel ou tour de boucle : sert à tester l'optimiseur.
    pub fn eager(mut self: Box<Self>) -> Box<Self> { self.hot = (1, 1); if self.jit_after != u32::MAX { self.jit_after = 1; self.jit_wait = true; } self }
    /// Permet le rechargement et les exécutions successives.
    pub fn live(mut self: Box<Self>) -> Box<Self> { self.live = true; self }
    /// Donne accès aux bibliothèques C que ce projet compile ou demande (voir `libs`).
    pub fn with_libs(mut self: Box<Self>, project: &std::path::Path) -> Box<Self> { self.libs = crate::libs::Libs::of(project); self }
    /// Exécute en natif les dépendances nommées (voir `bridge`).
    pub fn with_natives(mut self: Box<Self>, project: &std::path::Path, bin: &str, natives: &[String]) -> Res<Box<Self>> {
        if !natives.is_empty() { self.bridge = Some(hir_ty::attach_db(self.cx.db, || crate::bridge::Bridge::open(&self, project, bin, natives))?); }
        Ok(self)
    }
    /// Exécute une fonction sans paramètre et renvoie les octets de son résultat. Attend aussi les threads
    /// détachés qu'elle laisse : l'appelant peut ensuite utiliser la base, qui n'est pas partageable.
    pub fn run(&self, f: FunctionId) -> Result<Vec<u8>, Fault> {
        let r = self.inside(|| self.run_alone(f));
        while self.threads.load(std::sync::atomic::Ordering::SeqCst) != 0 { std::thread::sleep(std::time::Duration::from_micros(50)); }
        r
    }
    fn run_alone(&self, f: FunctionId) -> Result<Vec<u8>, Fault> {
        let (e, code) = self.locked(|| { let e = self.entry(Inst::Fn(f, GenericArgs::empty())); self.code(e).map(|c| (e, c)) })?;
        let l = layout(code.ret, code.align);
        let p = unsafe { std::alloc::alloc_zeroed(l) };
        let r = self.exec(e, &[], p);
        let v = unsafe { std::slice::from_raw_parts(p, code.ret).to_vec() };
        unsafe { std::alloc::dealloc(p, l) };
        r.map(|()| v)
    }
    /// Exécute un `main` comme le ferait un binaire, par `std::rt::lang_start`. Renvoie le code de sortie.
    pub fn main(&self, f: FunctionId, args: &[std::ffi::CString]) -> Result<i32, Fault> {
        crate::sync::guard_fork(&self.world);
        self.inside(|| {
            let (start, main) = self.locked(|| {
                let start = crate::find::function(self.cx.db, base_db::LangCrateOrigin::Std, &["rt", "lang_start"]).ok_or_else(|| "lang_start introuvable".to_owned())?;
                let ret = self.cx.norm(self.cx.open(self.cx.db.callable_item_signature(hir_def::CallableDefId::FunctionId(f)).instantiate_identity().skip_norm_wip()).output());
                let main = self.pointer(self.entry(Inst::Fn(f, GenericArgs::empty())), || crate::ffi::Sig::new(&self.cx, &[], ret, true));
                Ok::<_, String>((self.entry(Inst::Fn(start, GenericArgs::new_from_slice(&[ret.into()]))), main))
            })?;
            let argv: Vec<*const std::ffi::c_char> = args.iter().map(|a| a.as_ptr()).chain([std::ptr::null()]).collect();
            let (argc, argv, sigpipe, mut code) = (args.len(), argv.as_ptr(), 0u8, 0isize);
            let a = [&raw const main as *const u8, &raw const argc as *const u8, &raw const argv as *const u8, &raw const sigpipe];
            *self.main_thread.lock().unwrap() = Some(std::thread::current().id());
            match self.exec(start, &a, &raw mut code as *mut u8) { Err(Fault::Exit(c)) => code = c as isize, r => r? }
            self.outside(|| self.finish_thread());
            Ok(code as i32)
        })
    }
    /// Remet les statiques dans leur état initial, avant de relancer `main`. Faux si d'autres threads du
    /// programme tournent encore : elles leur appartiennent.
    pub fn rewind(&self) -> bool {
        if self.threads.load(std::sync::atomic::Ordering::SeqCst) != 0 { return false; }
        self.inside(|| for (p, b) in self.initial.borrow().iter() { unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), *p, b.len()); } });
        for (k, _) in self.keys.lock().unwrap().drain(..) { unsafe { libc::pthread_key_delete(k); } }
        true
    }
    /// Nombre d'instructions exécutées par `f`.
    pub fn count(&self, f: FunctionId) -> Result<u64, Fault> {
        self.ops.set(Some(0));
        let r = self.run(f);
        let n = self.ops.take().unwrap_or(0);
        r.map(|_| n)
    }
    /// IL d'une fonction, pour l'inspection.
    pub fn dump(&self, f: FunctionId) -> String { match &*self.body(Key::Item(DefWithBodyId::FunctionId(f).into())) { Ok(b) => format!("{b:?}"), Err(e) => e.clone() } }

    pub fn entry(&self, i: Inst<'db>) -> &'db Entry<'db> {
        self.entries.borrow_mut().entry(i).or_insert_with(|| Box::leak(Box::new(Entry::new(i))))
    }
    pub fn body(&self, k: Key<'db>) -> Rc<Res<Body<'db>>> {
        if let Some(b) = self.bodies.borrow().get(&k) { return b.clone(); }
        let root = match k { Key::Item(o) => Root::Item(o), Key::Closure(c) => Root::Closure(c), Key::Inline(o, e, r) => Root::Inline(o, e, r) };
        let b = Rc::new(lower::lower(self.cx.db, &root));
        self.bodies.borrow_mut().insert(k, b.clone());
        b
    }
    pub fn code(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        if let Some(c) = e.code.get() { return Ok(c); }
        // Un autre thread a pu la traduire pendant l'attente du verrou.
        self.locked(|| e.code.get().map_or_else(|| self.translate(e), Ok))
    }
    fn translate(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        let (name, lacking) = (self.name(&e.inst), self.lacking.get());
        let ctx = |m: String| format!("{m} [dans {name}]");
        let c = match shims::body(&self.cx, &e.inst).map_err(ctx)? {
            Some(b) => generate(self, e.inst, &b, GenericArgs::empty(), name.clone()),
            None => if let Inst::Poll(c, m, a) = e.inst {
                let c = self.cx.coroutine(c, m).map_err(ctx)?;
                generate(self, e.inst, &c.poll, a, name.clone())
            } else if let Inst::Drop(t) = e.inst && let Some((c, m, a)) = crate::coroutine::of(t) {
                let c = self.cx.coroutine(c, m).map_err(ctx)?;
                generate(self, e.inst, &c.drop, a, name.clone())
            } else {
                let (k, ga) = match e.inst {
                    Inst::Fn(f, a) => (Key::Item(DefWithBodyId::FunctionId(f).into()), a),
                    Inst::Closure(c, a) => (Key::Closure(c), a),
                    Inst::Const(c, a) => (Key::Item(DefWithBodyId::ConstId(c).into()), a),
                    Inst::Static(s) => (Key::Item(DefWithBodyId::StaticId(s).into()), GenericArgs::empty()),
                    Inst::Inline(o, x, r, a) => (Key::Inline(o, x, r), a),
                    _ => unreachable!(),
                };
                match &*self.body(k) { Ok(b) => generate(self, e.inst, b, ga, name.clone()), Err(m) => Err(m.clone()) }
            }
        }.map_err(ctx)?;
        // Ce code contient un échec que la session, qui a les bibliothèques, n'aura pas.
        if self.lacking.get() != lacking { return Err(format!("{name} : bibliothèques C pas encore chargées")); }
        let c: &'db Code<'db> = Box::leak(Box::new(c));
        c.entry.set(Some(e));
        e.code.set(Some(c));
        Ok(c)
    }
    /// Comme `code`, en optimisant les fonctions souvent appelées.
    #[inline(always)]
    fn warm(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        let Some(c) = e.code.get() else { return self.first(e) };
        if c.opt.is_some() {
            if self.jit_after != u32::MAX { if c.hits.tick() > self.jit_after && let Some(n) = self.compile(c) { return Ok(n); } }
            return Ok(c);
        }
        Ok(if c.hits.tick() > self.hot.0 { c.hits.set(0); self.speed_up(e, c) } else { c })
    }
    /// Premier appel : dans un programme rechargeable, une fonction qui ne se traduit pas panique.
    #[cold]
    fn first(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> { self.relieve(self.thread()); self.locked(|| self.first_alone(e)) }
    fn first_alone(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        match self.code(e) {
            Err(m) if self.live && !self.preparing.get() => {
                let c: &'db Code<'db> = Box::leak(Box::new(Code::trap(self.name(&e.inst), m)));
                c.entry.set(Some(e));
                e.code.set(Some(c));
                Ok(c)
            }
            r => { if let Some(b) = &self.bridge && r.is_ok() { b.reuse(self, e); return Ok(e.code.get().unwrap()); } r }
        }
    }
    /// Demande le code machine d'une fonction optimisée, ou le prend s'il est prêt.
    #[cold]
    fn compile(&self, c: &'db Code<'db>) -> Option<&'db Code<'db>> { self.locked(|| self.compile_alone(c)) }
    fn compile_alone(&self, c: &'db Code<'db>) -> Option<&'db Code<'db>> {
        // Prochain regard bientôt, ou jamais.
        c.hits.set(self.jit_after.saturating_sub(100));
        let mut j = c.jit.borrow_mut();
        if c.stale.get() { return None; }
        if let Jit::No = *j { *j = crate::jit::build(c, self.world.asked(), self.epoch.as_ptr() as usize).map_or(Jit::Done, |p| Jit::Pending(Box::new(p))); }
        let n = match &*j { Jit::Pending(p) => p.take(self.jit_wait), _ => None }?;
        *j = Jit::Done;
        let e = c.entry.get()?;
        n.entry.set(Some(e));
        // Appelable directement, si les arguments sont là où ses appelants les ont toujours mis.
        if e.shape.get().is_none_or(|s| s == n.shape()) { e.fix(&n); if let Some(Op::Jit { f, .. }) = n.ops.first() { n.addr.set(*f); } }
        let n: &'db Code<'db> = Box::leak(Box::new(n));
        self.compiled.set(self.compiled.get() + 1);
        e.code.set(Some(n));
        Some(n)
    }
    /// Optimise une fonction, après celles qu'elle appelle et qui ont déjà servi.
    #[cold]
    fn speed_up(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> &'db Code<'db> { if self.optimize && !c.stale.get() { self.locked(|| self.speed_up_alone(e, c)) } else { c } }
    fn speed_up_alone(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> &'db Code<'db> {
        if !self.optimize || c.stale.get() { return c; }
        if let Some(b) = &self.bridge { b.ask(self, e); }
        // Déjà fait, par un appel ou depuis un autre cadre.
        if let Some(n) = e.code.get() && n.opt.is_some() { return n; }
        let start = std::time::Instant::now();
        let nested = self.busy.borrow().len();
        self.busy.borrow_mut().push(e);
        let mut ir = opt::build(c);
        for f in ir.calls() {
            let Some(k) = f.code.get() else { continue };
            if k.opt.is_none() && k.ops.len() < 400 && !self.busy.borrow().iter().any(|b| std::ptr::eq(*b, f)) { self.speed_up(f, k); }
        }
        self.busy.borrow_mut().pop();
        // `KAO_OPT_MAX=n` : s'arrête après n fonctions, pour isoler un défaut de l'optimiseur.
        if let Some(max) = std::env::var("KAO_OPT_MAX").ok().and_then(|v| v.parse::<usize>().ok()) {
            static DONE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = DONE.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
            if n > max { return c; }
            if n == max { eprintln!("dernière optimisée : {}", c.name); }
        }
        ir.inline(&|e| self.editable(&e.inst));
        ir.optimize(c.ret);
        let n: &'db Code<'db> = Box::leak(Box::new(ir.emit(c)));
        // `KAO_CODE=nom` : code avant et après optimisation.
        if std::env::var("KAO_CODE").is_ok_and(|v| v == c.name) {
            for (title, c) in [("base", c), ("optimisé", n)] { eprintln!("== {} ({title}), cadre {}", c.name, c.frame); for (i, op) in c.ops.iter().enumerate() { eprintln!("{i:>4}  {op:?}"); } }
        }
        if nested == 0 { let (n, t) = self.optimized.get(); self.optimized.set((n + 1, t + start.elapsed())); }
        n.entry.set(Some(e));
        e.code.set(Some(n));
        n
    }
    pub fn owner_name(&self, o: InferBodyId<'db>) -> String { self.cx.owner_name(o) }
    pub fn name(&self, i: &Inst<'db>) -> String {
        match i {
            Inst::Fn(f, _) => FunctionSignature::of(self.cx.db, *f).name.as_str().to_owned(),
            Inst::Closure(..) => "{fermeture}".into(), Inst::Poll(c, ..) => format!("{}::{{async}}", self.owner_name(c.loc(self.cx.db).owner)), Inst::Const(..) | Inst::Inline(..) => "{constante}".into(), Inst::Static(_) => "{statique}".into(),
            Inst::StartPanic => "__rust_start_panic".into(), Inst::Drop(t) => format!("drop<{t:?}>"), Inst::Ctor(..) => "{constructeur}".into(),
            Inst::CallShim { .. } | Inst::ClosurePtr(_) => "{appel}".into(), Inst::Derive(k, _, t, _) => format!("{k:?}<{t:?}>"),
        }
    }
    pub fn tracked(&self, f: FunctionId) -> bool { *self.tracked.borrow_mut().entry(f).or_insert_with(|| crate::find::is_track_caller(self.cx.db, f)) }
    /// Place réservée à la position d'une expression, après son origine : (propriétaire, expression).
    pub fn location(&self, owner: InferBodyId<'db>, e: ExprId) -> *const u8 {
        *self.locations.borrow_mut().entry((owner, e)).or_insert_with(|| Box::leak(Box::new(Location { file: 0 as *const u8, len: 0, line: 0, col: 0, owner, expr: e })) as *mut Location<'_> as *mut u8)
    }
    /// Écrit `&'static Location` dans `d`.
    pub fn fill_location(&self, a: *const u8, d: *mut u8) -> Res<()> {
        static NOWHERE: Unknown = Unknown { file: "<inconnu>", line: 0, col: 0 };
        unsafe {
            let p = *(a as *const *mut Location<'db>);
            if p.is_null() { *(d as *mut *const Unknown) = &NOWHERE; return Ok(()); }
            // Le nom est écrit en dernier : s'il est là, le reste l'est aussi.
            let ready = &*((&raw const (*p).file) as *const crate::sync::Shared<usize>);
            if ready.get() == 0 {
                self.locked(|| {
                    if ready.get() != 0 { return; }
                    let (file, line, col) = self.position((*p).owner, (*p).expr).unwrap_or(("<inconnu>".into(), 0, 0));
                    ((*p).len, (*p).line, (*p).col) = (file.len(), line, col);
                    ready.set(self.leak(file.as_bytes()) as usize);
                });
            }
            *(d as *mut *mut Location<'db>) = p;
        }
        Ok(())
    }
    /// Donne aux positions déjà lues le vrai nom de leur fichier. Aucun programme ne doit tourner.
    pub fn relocate(&self) {
        for p in self.locations.borrow().values() {
            let p = *p as *mut Location<'db>;
            unsafe {
                if (*p).file.is_null() { continue; }
                let old = std::str::from_utf8_unchecked(std::slice::from_raw_parts((*p).file, (*p).len));
                let new = hir_expand::real(old.as_ref()).to_string_lossy().into_owned();
                if new != old { ((*p).file, (*p).len) = (self.leak(new.as_bytes()), new.len()); }
            }
        }
    }
    /// Recalcule en place les positions déjà lues des corps déplacés, et fige celles des corps remplacés.
    pub fn move_locations(&self, moved: &std::collections::HashSet<InferBodyId<'db>>, changed: &std::collections::HashSet<InferBodyId<'db>>) {
        self.locations.borrow_mut().retain(|(o, _), p| unsafe {
            if !moved.contains(o) { return true; }
            let p = *p as *mut Location<'db>;
            if changed.contains(o) { if (*p).file.is_null() { let f = "<ancienne version>"; ((*p).file, (*p).len) = (f.as_ptr(), f.len()); } return false; }
            if !(*p).file.is_null() && let Some((_, line, col)) = self.position(*o, (*p).expr) { ((*p).line, (*p).col) = (line, col); }
            true
        });
    }
    /// Fichier, ligne et colonne d'une expression ; pour une macro, ceux de son appel.
    fn position(&self, owner: InferBodyId<'db>, e: ExprId) -> Option<(String, u32, u32)> {
        let db = self.cx.db;
        let InferBodyId::DefWithBodyId(id) = owner else { return None };
        let (_, map) = hir_def::expr_store::Body::with_source_map(db, id);
        let src = map.expr_syntax(e).ok()?;
        let at = src.map(|p| p.text_range()).original_node_file_range_rooted(db);
        let file = at.file_id.file_id(db);
        let text = db.file_text(file).text(db);
        let before = &text[..usize::from(at.range.start())];
        let path = db.source_root(db.file_source_root(file).source_root_id(db)).source_root(db).path_for_file(&file)?.to_string();
        let line = before.bytes().filter(|b| *b == b'\n').count() as u32 + 1;
        Some((hir_expand::real(path.as_ref()).to_string_lossy().into_owned(), line, before.rsplit('\n').next()?.chars().count() as u32 + 1))
    }
    /// Évalue une constante une seule fois ; son adresse ne change plus.
    pub fn constant(&self, i: Inst<'db>) -> Res<*mut u8> {
        self.locked(|| { let known = self.constants.borrow().get(&i).copied(); known.map_or_else(|| self.evaluate(i), Ok) })
    }
    fn evaluate(&self, i: Inst<'db>) -> Res<*mut u8> {
        // Une constante mal résolue se demanderait elle-même sans fin.
        if self.evaluating.borrow().contains(&i) { return Err(format!("la constante {} dépend d'elle-même", self.constant_name(&i))); }
        self.evaluating.borrow_mut().push(i);
        let r = self.evaluate_alone(i);
        self.evaluating.borrow_mut().pop();
        r
    }
    fn constant_name(&self, i: &Inst<'db>) -> String {
        match i { Inst::Const(c, a) => format!("{}{a:?}", hir_def::signatures::ConstSignature::of(self.cx.db, *c).name.as_ref().map_or("_", |n| n.as_str())), i => self.name(i) }
    }
    fn evaluate_alone(&self, i: Inst<'db>) -> Res<*mut u8> {
        let e = self.entry(i);
        // Une statique a son adresse avant d'être traduite : son corps peut la contenir, ou nommer une autre statique qui la contient.
        let early = if let Inst::Static(s) = i {
            let b = self.body(Key::Item(DefWithBodyId::StaticId(s).into()));
            let l = self.cx.layout(b.as_ref().as_ref().map_err(Clone::clone)?.locals[RET as usize])?;
            let p = unsafe { std::alloc::alloc_zeroed(layout(l.size.bytes_usize(), (l.align.bytes() as usize).max(16))) };
            self.constants.borrow_mut().insert(i, p);
            Some(p)
        } else { None };
        let r = self.fill(i, e, early);
        if r.is_err() && early.is_some() { self.constants.borrow_mut().remove(&i); }
        r
    }
    fn fill(&self, i: Inst<'db>, e: &'db Entry<'db>, early: Option<*mut u8>) -> Res<*mut u8> {
        let c = self.code(e)?;
        let p = early.unwrap_or_else(|| unsafe { std::alloc::alloc_zeroed(layout(c.ret, c.align)) });
        let frame = c.keep.then(|| unsafe { std::alloc::alloc_zeroed(layout(c.frame, c.align)) });
        self.exec_in(e, &[], p, frame).map_err(|f| match f { Fault::Panic(m) => format!("panique dans une constante : {m}"), Fault::Error(m) => m, Fault::Exit(_) => "sortie pendant une constante".into() })?;
        if self.live && let Inst::Static(_) = i { self.initial.borrow_mut().push((p, unsafe { std::slice::from_raw_parts(p, c.ret) }.into())); }
        self.constants.borrow_mut().insert(i, p);
        Ok(p)
    }
    pub fn vtable(&self, t: Ty<'db>) -> Res<*const VTable<'db>> {
        if let Some(v) = self.vtables.borrow().get(&t) { return Ok(*v); }
        let l = self.cx.layout(t)?;
        let drop = if self.cx.needs_drop(t) { let p = self.cx.mk_ptr(t); self.pointer(self.entry(Inst::Drop(t)), || crate::ffi::Sig::new(&self.cx, &[p], self.cx.unit(), true)) } else { 0 };
        let v: *const VTable<'db> = Box::leak(Box::new(VTable { drop, size: l.size.bytes_usize(), align: l.align.bytes() as usize, ty: t, old: Cell::new(None) }));
        self.vtables.borrow_mut().insert(t, v);
        Ok(v)
    }
    /// Adresse de code qui appelle `e`, utilisable par du code compilé.
    pub fn pointer(&self, e: &'db Entry<'db>, sig: impl FnOnce() -> Res<crate::ffi::Sig>) -> usize { self.pointers.borrow_mut().get(Handle::new(self), e, sig) }
    /// Garde la première erreur d'un rappel, rendue au retour du code natif.
    pub fn fail(&self, f: Fault) {
        let failed = &self.thread().failed;
        let old = failed.take();
        failed.set(Some(old.unwrap_or(f)));
    }
    /// Le programme utilise du C compilé avec lui.
    pub fn uses_c(&self) -> bool { self.locked(|| self.libs.used()) }
    /// Adresse d'une fonction d'un bloc `extern`.
    pub fn extern_fn(&self, f: FunctionId) -> Res<usize> {
        let db = self.cx.db;
        let name = crate::find::symbol(db, f, FunctionSignature::of(db, f).name.as_str());
        // `std` est lue avec `cfg(miri)` et demande sa pile à Miri : sans trame, elle la dit « non prise en charge ».
        extern "C" fn no_frames(_: u64) -> usize { 0 }
        extern "C" fn no_frame(_: u64, _: *mut *mut ()) {}
        match name.as_str() {
            "miri_backtrace_size" => return Ok(no_frames as *const () as usize),
            "miri_get_backtrace" => return Ok(no_frame as *const () as usize),
            _ => {}
        }
        self.c_symbol(&name, || crate::find::links(db, f.lookup(db).container, f.krate(db)))?.ok_or_else(|| format!("fonction native {name} introuvable"))
    }
    fn c_symbol(&self, name: &str, link: impl FnOnce() -> Vec<crate::libs::Lib>) -> Res<Option<usize>> {
        let r = self.libs.find(name, link);
        if self.preparing.get() && !matches!(r, Ok(Some(_))) { self.lacking.set(self.lacking.get() + 1); }
        r
    }
    /// Statique d'un bloc `extern`.
    pub fn extern_static(&self, s: hir_def::StaticId) -> Res<*mut u8> {
        let i = crate::find::static_info(self.cx.db, s);
        // Liaison faible : la statique contient l'adresse du symbole, ou zéro.
        let p = if i.symbol == "__cxa_thread_atexit_impl" { Some(crate::sync::at_thread_exit as *const () as usize) } else if i.weak { crate::ffi::symbol(&i.symbol) } else { self.c_symbol(&i.symbol, || crate::find::links(self.cx.db, s.lookup(self.cx.db).container, s.krate(self.cx.db)))? };
        if i.weak { return Ok(Box::leak(Box::new(p.unwrap_or(0))) as *mut usize as *mut u8); }
        p.map(|p| p as *mut u8).ok_or_else(|| format!("symbole {} introuvable", i.symbol))
    }
    pub fn leak(&self, b: &[u8]) -> *const u8 { *self.bytes.borrow_mut().entry(b.into()).or_insert_with(|| Box::leak::<'static>(b.to_vec().into_boxed_slice()).as_ptr()) }

    fn push(&self, t: &Thread, code: &'db Code<'db>) -> Result<*mut u8, Fault> {
        let at = t.sp.get().next_multiple_of(code.align);
        if at + code.frame > t.end { return Err(Fault::Error("pile épuisée".into())); }
        t.sp.set(at + code.frame);
        Ok(at as *mut u8)
    }

    /// Exécute `e` jusqu'à son retour, sans récursion de l'hôte pour les appels interprétés.
    pub fn exec(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8) -> Result<(), Fault> { self.exec_in(e, args, ret, None) }
    /// `frame` : cadre à utiliser à la place de la pile, pour des temporaires qui survivent à l'appel.
    fn exec_in(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8, frame: Option<*mut u8>) -> Result<(), Fault> {
        let t = self.thread();
        let sp0 = t.sp.get();
        // Deux versions de la boucle : le comptage ne coûte rien quand il est absent.
        let r = if self.ops.get().is_some() { self.exec_inner::<true>(e, args, ret, frame) } else { self.exec_inner::<false>(e, args, ret, frame) };
        t.sp.set(sp0);
        r
    }
    fn exec_inner<const COUNT: bool>(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8, frame: Option<*mut u8>) -> Result<(), Fault> {
        unsafe {
            let mut frames: Vec<Frame<'db>> = vec![];
            let mut code = if frame.is_some() { self.code(e)? } else { self.warm(e)? };
            let t = self.thread();
            let mut sp = t.sp.get();
            let mut base = match frame { Some(f) => f, None => self.push(t, code)? };
            let mut out = ret;
            for (a, (o, n)) in args.iter().zip(&code.args) { std::ptr::copy(*a, base.add(*o as usize), *n); }
            for (o, _) in code.args.iter().skip(args.len()) { *(base.add(*o as usize) as *mut usize) = 0; }
            let mut pc = 0usize;
            let mut payload = [0usize; 2];
            // Entre dans une fonction ; `$fill` écrit les arguments dans le nouveau cadre.
            macro_rules! enter { ($e:expr, $d:expr, $next:expr, $unwind:expr, $catch:expr, |$nb:ident, $nc:ident| $fill:block) => {{
                let $nc = self.warm($e).map_err(|m| self.trace(m, code, &frames))?;
                if self.world.contended() { self.pause(); }
                if self.trace { crate::last::call(frames.len(), &$nc.name); }
                let dest = $d;
                let old = t.sp.get();
                let $nb = self.push(t, $nc)?;
                $fill
                frames.push(Frame { code, base, sp, ret: out, next: $next, unwind: $unwind, catch: $catch });
                code = $nc; base = $nb; sp = old; out = dest; pc = 0;
            }} }
            macro_rules! raise { ($u:expr) => {{
                let mut u: u32 = $u;
                loop {
                    if u != NONE { pc = u as usize; break; }
                    let Some(f) = frames.pop() else { t.unwound.set(payload); return Err(Fault::Panic(payload_text(self, payload))); };
                    t.sp.set(sp);
                    code = f.code; base = f.base; sp = f.sp; out = f.ret;
                    u = f.unwind;
                    if let Some((data, catch)) = f.catch {
                        // `catch_unwind` : on prévient l'appelant par sa fonction de récupération.
                        let payload = Box::into_raw(Box::new(payload)) as *mut u8;
                        let Some(e) = crate::ffi::entry_of(catch) else { return Err(Fault::Error("récupération native".into())) };
                        static mut VOID: [u8; 16] = [0; 16];
                        enter!(e, (&raw mut VOID) as *mut u8, f.next, NONE, None, |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut *const u8) = data;
                            *(nb.add(nc.args[1].0 as usize) as *mut *mut u8) = payload;
                        });
                        break;
                    }
                }
            }} }
            macro_rules! leave { () => {{
                std::ptr::copy(base, out, code.ret);
                let Some(f) = frames.pop() else { return Ok(()) };
                if f.catch.is_some() { (out as *mut u32).write_unaligned(0); }
                t.sp.set(sp);
                code = f.code; base = f.base; sp = f.sp; out = f.ret; pc = f.next as usize;
            }} }
            loop {
                debug_assert!(pc < code.ops.len());
                // Les sauts visent toujours le début d'un bloc, et chaque bloc finit par un saut.
                let op = code.ops.get_unchecked(pc);
                pc += 1;
                if COUNT { self.ops.set(self.ops.get().map(|n| n + 1)); }
                match op {
                    Op::Jump(t) => pc = *t as usize,
                    Op::Yield => if self.world.contended() { self.pause(); },
                    Op::Loop(to) => {
                        pc = *to as usize;
                        if self.world.contended() { self.pause(); }
                        if code.hits.tick() > self.hot.1 {
                            code.hits.set(0);
                            // Le nouveau cadre prolonge l'ancien : les registres restent en place.
                            let new = self.speed_up(code.entry.get().unwrap(), code);
                            let start = base as usize;
                            if let Some((_, to)) = new.osr.iter().find(|r| r.0 == *to) && start >= t.stack as usize && start + new.frame <= t.end {
                                code = new;
                                pc = *to as usize;
                                t.sp.set(start + new.frame);
                            }
                        }
                    }
                    Op::Fast { f, k } => {
                        f(base, k);
                        // Les opérations rapides se suivent souvent : pas besoin de repasser par l'aiguillage.
                        while let Op::Fast { f, k } = code.ops.get_unchecked(pc) {
                            pc += 1;
                            if COUNT { self.ops.set(self.ops.get().map(|n| n + 1)); }
                            f(base, k);
                        }
                    }
                    Op::FastBr { f, k, yes, no } => pc = if f(base, k) { *yes } else { *no } as usize,
                    Op::FastOv { f, k, fail } => if f(base, k) { pc = *fail as usize },
                    Op::FastAssert { f, k, expected, fail } => if f(base, k) != *expected { pc = *fail as usize },
                    Op::Switch { a, t, cases, other } => { let x = rd(a, base, t.size); pc = cases.iter().find(|c| trunc(c.0, t.size) == x).map_or(*other, |c| c.1) as usize; }
                    Op::Assert { a, expected, fail } => if (rd(a, base, 1) != 0) != *expected { pc = *fail as usize },
                    Op::Call { e, args, d, next, unwind, .. } => enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                        let args_len = args.len();
                        for (v, (o, n)) in args.iter().zip(&nc.args) { let mut c = 0; std::ptr::copy(src(v, base, &mut c), nb.add(*o as usize), *n); }
                        // Position de l'appelant inconnue à travers un pointeur ou une table virtuelle.
                        for (o, _) in nc.args.iter().skip(args_len) { *(nb.add(*o as usize) as *mut usize) = 0; }
                    }),
                    Op::CallPtr { f, args, d, next, unwind, sig, seen, .. } => {
                        let target = rd(f, base, 8) as usize;
                        let Some(e) = crate::ffi::entry_of(target) else {
                            let (mut c, mut p) = ([0u128; 16], [std::ptr::null_mut::<u8>(); 16]);
                            for (i, v) in args.iter().enumerate() { p[i] = src(v, base, &mut c[i]) as *mut u8; }
                            let s = (**sig).as_ref().map_err(|m| self.trace(format!("pointeur natif : {m}"), code, &frames))?;
                            s.call(Handle::new(self), target, &p, lp(d, base).0).map_err(|m| self.trace(m, code, &frames))?;
                            pc = *next as usize;
                            continue;
                        };
                        if seen.get().is_none() { seen.set(Some(e)); }
                        enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                            let args_len = args.len();
                            for (v, (o, n)) in args.iter().zip(&nc.args) { let mut c = 0; std::ptr::copy(src(v, base, &mut c), nb.add(*o as usize), *n); }
                        // Position de l'appelant inconnue à travers un pointeur ou une table virtuelle.
                        for (o, _) in nc.args.iter().skip(args_len) { *(nb.add(*o as usize) as *mut usize) = 0; }
                        })
                    }
                    Op::CallDyn(y) => {
                        let mut c = 0;
                        let vt = match (&y.args[0], y.by_value) { (Val::P(p), true) => lp(p, base).1, (v, _) => (src(v, base, &mut c) as *const usize).add(1).read_unaligned() };
                        let known = y.seen.find(vt);
                        let e = match known {
                            Some(e) => e,
                            None => self.locked(|| {
                                let ty = (*(vt as *const VTable<'db>)).ty;
                                let ga = GenericArgs::new_from_iter(y.ga.iter().enumerate().map(|(i, a)| if i == 0 { ty.into() } else { a }));
                                let e = match resolve(&self.cx, y.f, ga)? { To::Inst(i) => match (*(vt as *const VTable<'db>)).old.get() { Some(o) => self.old_method(o, i), None => self.entry(i) }, _ => return Err("cible virtuelle native".to_owned()) };
                                y.seen.push(vt, e);
                                Ok(e)
                            }).map_err(|m| self.trace(m, code, &frames))?,
                        };
                        enter!(e, lp(&y.d, base).0, y.next, y.unwind, None, |nb, nc| {
                            let args_len = y.args.len();
                            for (v, (o, n)) in y.args.iter().zip(&nc.args) { let mut c = 0; std::ptr::copy(src(v, base, &mut c), nb.add(*o as usize), *n); }
                        // Position de l'appelant inconnue à travers un pointeur ou une table virtuelle.
                        for (o, _) in nc.args.iter().skip(args_len) { *(nb.add(*o as usize) as *mut usize) = 0; }
                        })
                    }
                    Op::DropAt { e, p, next, unwind } => {
                        let (a, m) = lp(p, base);
                        let e = match e { Some(e) => *e, None => { let d = (*(m as *const VTable<'db>)).drop; if d == 0 { pc = *next as usize; continue; } crate::ffi::entry_of(d).ok_or_else(|| Fault::Error("destructeur natif".into()))? } };
                        enter!(e, base, *next, *unwind, None, |nb, nc| {
                            // Un code remplacé par une erreur n'a pas de paramètre.
                            if let Some(&(o, n)) = nc.args.first() {
                                let s = nb.add(o as usize) as *mut usize;
                                *s = a as usize;
                                if n == 16 { *s.add(1) = m; }
                            }
                        })
                    }
                    Op::Native { f, args, d, .. } => {
                        if let Err(m) = native(f, args, d, base) { return Err(match t.exiting.take() { Some(c) => Fault::Exit(c), None => self.trace(m, code, &frames) }); }
                    }
                    Op::Catch { args, d, next } => {
                        let (f, data, catch) = (rd(&args[0], base, 8), rd(&args[1], base, 8), rd(&args[2], base, 8));
                        // 1 si l'appel panique : écrit d'avance, corrigé au retour normal par `Return`.
                        (lp(d, base).0 as *mut u32).write_unaligned(1);
                        let Some(e) = crate::ffi::entry_of(f as usize) else { return Err(Fault::Error("catch_unwind sur une fonction native".into())) };
                        enter!(e, lp(d, base).0, *next, NONE, Some((data as usize as *const u8, catch as usize)), |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut u64) = data as u64;
                        })
                    }
                    Op::Raise { a, unwind } => { let p = rd(a, base, 16); payload = [p as usize, (p >> 64) as usize]; if std::env::var_os("KAO_PILE").is_some() { eprintln!("panic : {:?}", self.trace(String::new(), code, &frames)); } raise!(*unwind) }
                    Op::Return => leave!(),
                    Op::Resume => raise!(NONE),
                    Op::Unreachable => return Err(self.trace("instruction inatteignable exécutée".into(), code, &frames)),
                    Op::Failed => { let m = crate::jit::error(); return Err(match t.exiting.take() { Some(c) => Fault::Exit(c), None => self.trace(m, code, &frames) }); }
                    Op::Jit { f, entry } => {
                        let f: extern "C" fn(*mut u8, u32, *const Thread) -> u32 = std::mem::transmute(*f);
                        let r = f(base, *entry, t);
                        if r == crate::jit::DONE { leave!(); continue; }
                        pc = r as usize;
                        // Appels directs en suspens : leurs cadres deviennent ceux de l'interpréteur.
                        let mut recs = t.recs.borrow_mut();
                        while let Some(r) = recs.pop() {
                            let (next, unwind) = match &code.ops[pc] {
                                Op::Call { next, unwind, .. } | Op::CallPtr { next, unwind, .. } | Op::DropAt { next, unwind, .. } => (*next, *unwind),
                                Op::CallDyn(y) => (y.next, y.unwind),
                                _ => unreachable!("appel en suspens"),
                            };
                            frames.push(Frame { code, base, sp, ret: out, next, unwind, catch: None });
                            (code, base, sp, out, pc) = (&*(r.code as *const Code<'db>), r.base, r.sp, r.out, r.pc as usize);
                        }
                    }
                    Op::Tick(b) => {
                        if self.world.contended() { self.pause(); }
                        if code.hits.tick() > self.jit_after && let Some(n) = self.compile(code) && let Some((_, to)) = n.heads.iter().find(|h| h.0 == *b) { code = n; pc = *to as usize; }
                    }
                    Op::Trap(m) => {
                        let panic = self.live.then(|| self.locked(|| crate::find::function(self.cx.db, base_db::LangCrateOrigin::Core, &["panicking", "panic"]).map(|f| self.entry(Inst::Fn(f, GenericArgs::empty()))))).flatten();
                        let Some(e) = panic else { return Err(self.trace(m.clone(), code, &frames)) };
                        let text = format!("code non exécutable : {m}");
                        let text = [self.locked(|| self.leak(text.as_bytes())) as usize, text.len()];
                        enter!(e, base, NONE, NONE, None, |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut [usize; 2]) = text;
                            for (o, _) in nc.args.iter().skip(1) { *(nb.add(*o as usize) as *mut usize) = 0; }
                        })
                    }
                    op => pure(op, base),
                }
            }
        }
    }
    fn trace(&self, m: String, code: &Code<'db>, frames: &[Frame<'db>]) -> Fault {
        let at: Vec<&str> = std::iter::once(code.name.as_str()).chain(frames.iter().rev().map(|f| f.code.name.as_str())).take(std::env::var("KAO_PILE").ok().and_then(|n| n.parse().ok()).unwrap_or(6)).collect();
        Fault::Error(format!("{m} [pile : {}]", at.join(" < ")))
    }
}

/// Instruction sans saut ni appel.
#[inline(always)]
pub unsafe fn pure(op: &Op<'_>, base: *mut u8) {
    unsafe {
        match op {
            Op::Copy { d, s, n } => {
                let d = lp(d, base).0;
                match s {
                    Val::P(s) => std::ptr::copy(lp(s, base).0, d, *n),
                    Val::C(c) => std::ptr::copy(c as *const u128 as *const u8, d, (*n).min(16)),
                    Val::M(p) => std::ptr::copy(*p, d, *n),
                }
            }
            Op::Addr { d, p, fat } => {
                let (a, m) = lp(p, base);
                let d = lp(d, base).0 as *mut usize;
                d.write_unaligned(a as usize);
                if *fat { d.add(1).write_unaligned(m); }
            }
            Op::Bin { op, t, u, d, a, b } => {
                let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                let (v, _) = arith(*op, *t, x, y, *u);
                wr(lp(d, base).0, v, if op.is_cmp() { 1 } else { t.size });
            }
            Op::Checked { op, t, u, d, f, a, b } => {
                let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                let (v, o) = arith(*op, *t, x, y, *u);
                wr(lp(d, base).0, v, t.size);
                *lp(f, base).0 = o as u8;
            }
            Op::BytesEq { d, a, b, len } => {
                let n = if len.is_some() { 8 } else { 16 };
                let (x, y) = (rd(a, base, n), rd(b, base, n));
                let (nx, ny) = len.map_or(((x >> 64) as usize, (y >> 64) as usize), |l| (l, l));
                let eq = nx == ny && std::slice::from_raw_parts(x as u64 as *const u8, nx) == std::slice::from_raw_parts(y as u64 as *const u8, ny);
                *lp(d, base).0 = eq as u8;
            }
            Op::Un { op, t, d, a } => {
                let x = rd(a, base, t.size.max(1));
                let v = match (op, t.kind, t.size) {
                    (_, _, 0) => x ^ 1,
                    (Un::Not, ..) => !x,
                    (Un::Neg, Kind::F, n) => x ^ (1u128 << (n as u32 * 8 - 1)),
                    (Un::Neg, ..) => x.wrapping_neg(),
                };
                wr(lp(d, base).0, v, t.size.max(1));
            }
            Op::Conv { from, to, d, a } => { let x = rd(a, base, from.size); wr(lp(d, base).0, convert(*from, *to, x), to.size); }
            Op::Fatten { d, s, meta } => {
                let p = rd(s, base, 8) as usize;
                let d = lp(d, base).0 as *mut usize;
                d.write_unaligned(p);
                d.add(1).write_unaligned(*meta);
            }
            Op::Repeat { d, s, n, count } => {
                let d = lp(d, base).0;
                let mut c = 0;
                let s = src(s, base, &mut c);
                if *n == 1 { std::ptr::write_bytes(d, *s, *count); } else { for i in 0..*count { std::ptr::copy(s, d.add(i * n), *n); } }
            }
            Op::SetTag { d, tag, variant } => set_tag(lp(d, base).0, tag, *variant),
            Op::Variant { d, p, tag, discr, size } => {
                let v = get_variant(lp(p, base).0, tag);
                wr(lp(d, base).0, match discr { Some(t) => t[v as usize], None => v as u128 }, *size);
            }
            Op::Load { d, p, n } => crate::intrinsics::atomic_load(rd(p, base, 8) as usize as *const u8, lp(d, base).0, *n),
            Op::Store { p, s, n } => { let mut c = 0; crate::intrinsics::atomic_store(rd(p, base, 8) as usize as *mut u8, src(s, base, &mut c), *n) }
            Op::Len { d, p, fixed } => { let n = match fixed { Some(n) => *n, None => lp(p, base).1 }; (lp(d, base).0 as *mut usize).write_unaligned(n); }
            _ => unreachable!("instruction de contrôle"),
        }
    }
}
/// Appelle une fonction native avec des arguments du cadre.
#[inline(always)]
pub unsafe fn native(f: &crate::intrinsics::NativeFn, args: &[Val], d: &Lp, base: *mut u8) -> Res<()> {
    unsafe {
        let mut c = [0u128; 16];
        let mut p = [std::ptr::null_mut::<u8>(); 16];
        for (i, v) in args.iter().enumerate() { p[i] = src(v, base, &mut c[i]) as *mut u8; }
        f(&p, lp(d, base).0)
    }
}

/// Adresse et métadonnées d'une place.
#[inline(always)]
unsafe fn lp(p: &Lp, base: *mut u8) -> (*mut u8, usize) {
    unsafe {
        let (mut a, mut m) = (base.add(p.base as usize), 0usize);
        for s in p.steps.iter() {
            match *s {
                Step::Off(o) => a = a.wrapping_add(o),
                Step::Deref => a = (a as *const *mut u8).read_unaligned(),
                Step::DerefFat => { m = (a as *const usize).add(1).read_unaligned(); a = (a as *const *mut u8).read_unaligned(); }
                Step::Index { local, stride } => a = a.wrapping_add((base.add(local as usize) as *const usize).read_unaligned().wrapping_mul(stride)),
                Step::FromEnd { offset, stride } => a = a.wrapping_add((m - offset) * stride),
                Step::Sub { from, cut, stride } => { a = a.wrapping_add(from * stride); m -= cut; }
                Step::DynOff(o) => a = a.wrapping_add(o.next_multiple_of((*(m as *const VTable<'_>)).align)),
            }
        }
        (a, m)
    }
}
#[inline(always)]
unsafe fn src(v: &Val, base: *mut u8, c: &mut u128) -> *const u8 {
    match v { Val::P(p) => unsafe { lp(p, base).0 }, Val::C(x) => { *c = *x; c as *const u128 as *const u8 } Val::M(p) => *p }
}
#[inline(always)]
unsafe fn rd(v: &Val, base: *mut u8, n: u8) -> u128 { match v { Val::C(c) => *c, Val::P(p) => unsafe { load(lp(p, base).0, n) }, Val::M(p) => unsafe { load(*p, n) } } }
#[inline(always)]
pub unsafe fn load(p: *const u8, n: u8) -> u128 {
    unsafe { match n { 0 => 0, 1 => *p as u128, 2 => (p as *const u16).read_unaligned() as u128, 4 => (p as *const u32).read_unaligned() as u128, 8 => (p as *const u64).read_unaligned() as u128, 16 => (p as *const u128).read_unaligned(), _ => { let mut b = 0u128; std::ptr::copy(p, &mut b as *mut u128 as *mut u8, n as usize); b } } }
}
#[inline(always)]
pub unsafe fn wr(p: *mut u8, v: u128, n: u8) {
    unsafe { match n { 0 => {}, 1 => *p = v as u8, 2 => (p as *mut u16).write_unaligned(v as u16), 4 => (p as *mut u32).write_unaligned(v as u32), 8 => (p as *mut u64).write_unaligned(v as u64), _ => std::ptr::copy(&v as *const u128 as *const u8, p, n as usize) } }
}
pub fn sext(v: u128, n: u8) -> i128 { if n == 0 || n >= 16 { v as i128 } else { let s = 128 - n as u32 * 8; ((v << s) as i128) >> s } }

/// Résultat (non tronqué) et débordement.
pub fn arith(op: Bin, t: Num, a: u128, b: u128, u: Num) -> (u128, bool) {
    use Bin::*;
    macro_rules! float { ($f:ty, $b:ty) => {{
        let (x, y) = (<$f>::from_bits(a as $b), <$f>::from_bits(b as $b));
        let r = match op { Add => x + y, Sub => x - y, Mul => x * y, Div => x / y, Rem => x % y,
            Eq => return ((x == y) as u128, false), Ne => return ((x != y) as u128, false), Lt => return ((x < y) as u128, false),
            Le => return ((x <= y) as u128, false), Gt => return ((x > y) as u128, false), Ge => return ((x >= y) as u128, false), _ => unreachable!() };
        (r.to_bits() as u128, false)
    }} }
    macro_rules! int { ($x:expr, $y:expr, $fits:expr) => {{
        let (x, y) = ($x, $y);
        let o = |(r, o): (_, bool)| { let r = r; (r as u128, o || !$fits(r)) };
        match op {
            Add => o(x.overflowing_add(y)), Sub => o(x.overflowing_sub(y)), Mul => o(x.overflowing_mul(y)),
            Div => if y == 0 { (0, true) } else { o(x.overflowing_div(y)) }, Rem => if y == 0 { (0, true) } else { o(x.overflowing_rem(y)) },
            And => ((x & y) as u128, false), Or => ((x | y) as u128, false), Xor => ((x ^ y) as u128, false),
            Eq => ((x == y) as u128, false), Ne => ((x != y) as u128, false), Lt => ((x < y) as u128, false),
            Le => ((x <= y) as u128, false), Gt => ((x > y) as u128, false), Ge => ((x >= y) as u128, false),
            Shl | Shr => {
                let bits = t.size as u128 * 8;
                let n = (b & (bits - 1)) as u32;
                (if op == Shl { (x << n) as u128 } else { (x >> n) as u128 }, trunc(b, u.size) >= bits)
            }
        }
    }} }
    match (t.kind, t.size) {
        (Kind::F, 4) => float!(f32, u32),
        (Kind::F, _) => float!(f64, u64),
        (Kind::I, n) => int!(sext(a, n), sext(b, if matches!(op, Shl | Shr) { u.size } else { n }), |r: i128| sext(r as u128, n) == r),
        // L'adresse d'un pointeur large pèse plus que ses métadonnées.
        (Kind::Fat, _) => int!(a.rotate_left(64), b.rotate_left(64), |_: u128| true),
        (Kind::U, n) => int!(a, b, |r: u128| trunc(r, n) == r),
    }
}

pub fn convert(f: Num, t: Num, x: u128) -> u128 {
    macro_rules! to_int { ($v:expr) => {{ let v = $v; if t.kind == Kind::I {
        let (lo, hi) = (sext(1u128 << (t.size as u32 * 8 - 1), t.size), sext((1u128 << (t.size as u32 * 8 - 1)) - 1, t.size));
        (v as i128).clamp(lo, hi) as u128
    } else { (v as u128).min(trunc(u128::MAX, t.size)) } }} }
    match (f.kind, t.kind) {
        (Kind::F, Kind::F) => match (f.size, t.size) {
            (4, 8) => (f32::from_bits(x as u32) as f64).to_bits() as u128,
            (8, 4) => (f64::from_bits(x as u64) as f32).to_bits() as u128,
            _ => x,
        },
        (Kind::F, _) => if f.size == 4 { to_int!(f32::from_bits(x as u32)) } else { to_int!(f64::from_bits(x as u64)) },
        (k, Kind::F) => match (k == Kind::I, t.size) {
            (true, 4) => (sext(x, f.size) as f32).to_bits() as u128, (true, _) => (sext(x, f.size) as f64).to_bits() as u128,
            (false, 4) => (x as f32).to_bits() as u128, (false, _) => (x as f64).to_bits() as u128,
        },
        (Kind::I, _) => sext(x, f.size) as u128,
        _ => x,
    }
}

pub unsafe fn get_variant(p: *const u8, t: &Tag) -> u32 {
    match &t.enc {
        Enc::Single(v) => *v,
        Enc::Direct(d) => { let x = unsafe { load(p.add(t.off), t.size) }; d.iter().position(|d| *d == x).unwrap_or(0) as u32 }
        Enc::Niche { untagged, first, last, start } => {
            let r = trunc(unsafe { load(p.add(t.off), t.size) }.wrapping_sub(*start), t.size);
            if r <= (*last - *first) as u128 { *first + r as u32 } else { *untagged }
        }
    }
}
pub unsafe fn set_tag(p: *mut u8, t: &Tag, v: u32) {
    match &t.enc {
        Enc::Single(_) => {}
        Enc::Direct(d) => unsafe { wr(p.add(t.off), d[v as usize], t.size) },
        Enc::Niche { untagged, first, start, .. } => if v != *untagged { unsafe { wr(p.add(t.off), start.wrapping_add((v - first) as u128), t.size) } },
    }
}
/// Texte d'une panique non rattrapée, si sa charge est une chaîne.
fn payload_text(m: &Machine<'_>, p: [usize; 2]) -> String {
    let t = m.locked(|| format!("{:?}", unsafe { (*(p[1] as *const VTable<'_>)).ty }));
    unsafe {
        if t.starts_with('&') && t.ends_with("str") { return (*(p[0] as *const &str)).to_owned(); }
        if t.contains("String") { return (*(p[0] as *const String)).clone(); }
    }
    format!("charge de type {t}")
}

/// Machine vue depuis les fonctions natives, qui ne peuvent pas porter sa durée de vie.
#[derive(Clone, Copy)]
pub struct Handle(*const ());
// Les accès sont protégés comme décrit dans `sync`.
unsafe impl Send for Handle {}
impl Handle {
    pub fn new(m: &Machine<'_>) -> Self { Handle(m as *const Machine<'_> as *const ()) }
    /// La machine vit dans une boîte et n'est jamais détruite avant son code.
    pub fn raw(&self) -> usize { self.0 as usize }
    /// # Safety
    /// `p` doit venir de `raw`.
    pub unsafe fn from_raw(p: usize) -> Self { Handle(p as *const ()) }
    pub fn get(&self) -> &Machine<'static> { unsafe { &*(self.0 as *const Machine<'static>) } }
}
