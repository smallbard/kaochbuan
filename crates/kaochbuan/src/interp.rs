//! La machine : table des fonctions, constantes, et boucle d'exécution sur mémoire native.
use std::{cell::{Cell, RefCell}, collections::HashMap, rc::Rc};

use base_db::Crate;
use hir_def::{DefWithBodyId, FunctionId, signatures::FunctionSignature};
use hir_ty::{db::HirDatabase, next_solver::{GenericArgs, Ty}};

use crate::{Res, code::*, il::*, lower::{self, Root}, shims, ty::Cx};

/// Pourquoi l'exécution s'est arrêtée.
#[derive(Debug, Clone)]
pub enum Fault { Panic(String), Error(String) }
impl From<String> for Fault { fn from(s: String) -> Fault { Fault::Error(s) } }

/// Table virtuelle. Les méthodes sont cherchées par type concret au premier appel.
#[repr(C)]
pub struct VTable<'db> { pub drop: usize, pub size: usize, pub align: usize, pub ty: Ty<'db> }

const STACK: usize = 64 << 20;

pub struct Machine<'db> {
    pub cx: Cx<'db>,
    entries: RefCell<HashMap<Inst<'db>, &'db Entry<'db>>>,
    bodies: RefCell<HashMap<(Key<'db>, ()), Rc<Res<Body<'db>>>>>,
    constants: RefCell<HashMap<Inst<'db>, *mut u8>>,
    vtables: RefCell<HashMap<Ty<'db>, *const VTable<'db>>>,
    bytes: RefCell<HashMap<Box<[u8]>, *const u8>>,
    stack: *mut u8,
    /// `KAO_TRACE=1` : écrit chaque entrée de fonction sur la sortie d'erreur.
    trace: bool,
    sp: Cell<usize>,
    /// Instructions exécutées par `count`.
    ops: Cell<Option<u64>>,
}
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
enum Key<'db> { Item(hir_ty::InferBodyId<'db>), Closure(hir_ty::db::InternedClosureId<'db>), Inline(hir_ty::InferBodyId<'db>, hir_def::hir::ExprId, bool) }

struct Frame<'db> { code: &'db Code<'db>, base: *mut u8, sp: usize, ret: *mut u8, next: u32, unwind: u32, catch: Option<(*const u8, usize)> }

fn layout(n: usize, a: usize) -> std::alloc::Layout { std::alloc::Layout::from_size_align(n.max(1), a.max(1)).unwrap() }

impl<'db> Machine<'db> {
    pub fn new(db: &'db dyn HirDatabase, krate: Crate) -> Self {
        let stack = unsafe { std::alloc::alloc_zeroed(layout(STACK, 4096)) };
        Machine { cx: Cx::new(db, Cx::env_empty(krate), false), entries: Default::default(), bodies: Default::default(), constants: Default::default(), vtables: Default::default(), bytes: Default::default(), stack, trace: std::env::var_os("KAO_TRACE").is_some(), sp: Cell::new(0), ops: Cell::new(None) }
    }
    /// Exécute une fonction sans paramètre et renvoie les octets de son résultat.
    pub fn run(&self, f: FunctionId) -> Result<Vec<u8>, Fault> {
        let e = self.entry(Inst::Fn(f, GenericArgs::empty()));
        let code = self.code(e)?;
        let l = layout(code.ret, code.align);
        let p = unsafe { std::alloc::alloc_zeroed(l) };
        self.sp.set(0);
        let r = self.exec(e, &[], p);
        let v = unsafe { std::slice::from_raw_parts(p, code.ret).to_vec() };
        unsafe { std::alloc::dealloc(p, l) };
        r.map(|()| v)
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
        self.entries.borrow_mut().entry(i).or_insert_with(|| Box::leak(Box::new(Entry { inst: i, code: Cell::new(None) })))
    }
    fn body(&self, k: Key<'db>) -> Rc<Res<Body<'db>>> {
        if let Some(b) = self.bodies.borrow().get(&(k, ())) { return b.clone(); }
        let root = match k { Key::Item(o) => Root::Item(o), Key::Closure(c) => Root::Closure(c), Key::Inline(o, e, r) => Root::Inline(o, e, r) };
        let b = Rc::new(lower::lower(self.cx.db, &root));
        self.bodies.borrow_mut().insert((k, ()), b.clone());
        b
    }
    fn code(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        if let Some(c) = e.code.get() { return Ok(c); }
        let name = self.name(&e.inst);
        let ctx = |m: String| format!("{m} [dans {name}]");
        let c = match shims::body(&self.cx, &e.inst).map_err(ctx)? {
            Some(b) => generate(self, e.inst, &b, GenericArgs::empty(), name.clone()),
            None => {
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
        let c: &'db Code<'db> = Box::leak(Box::new(c));
        e.code.set(Some(c));
        Ok(c)
    }
    fn name(&self, i: &Inst<'db>) -> String {
        match i {
            Inst::Fn(f, _) => FunctionSignature::of(self.cx.db, *f).name.as_str().to_owned(),
            Inst::Closure(..) => "{fermeture}".into(), Inst::Const(..) | Inst::Inline(..) => "{constante}".into(), Inst::Static(_) => "{statique}".into(),
            Inst::Drop(t) => format!("drop<{t:?}>"), Inst::Ctor(..) => "{constructeur}".into(),
            Inst::CallShim { .. } | Inst::ClosurePtr(_) => "{appel}".into(), Inst::Derive(k, _, t, _) => format!("{k:?}<{t:?}>"),
        }
    }
    /// Évalue une constante une seule fois ; son adresse ne change plus.
    pub fn constant(&self, i: Inst<'db>) -> Res<*mut u8> {
        if let Some(p) = self.constants.borrow().get(&i) { return Ok(*p); }
        let e = self.entry(i);
        let c = self.code(e)?;
        let p = unsafe { std::alloc::alloc_zeroed(layout(c.ret, c.align)) };
        // Posée avant l'évaluation : une statique peut contenir sa propre adresse.
        if let Inst::Static(_) = i { self.constants.borrow_mut().insert(i, p); }
        self.exec(e, &[], p).map_err(|f| match f { Fault::Panic(m) => format!("panique dans une constante : {m}"), Fault::Error(m) => m })?;
        self.constants.borrow_mut().insert(i, p);
        Ok(p)
    }
    pub fn vtable(&self, t: Ty<'db>) -> Res<*const VTable<'db>> {
        if let Some(v) = self.vtables.borrow().get(&t) { return Ok(*v); }
        let l = self.cx.layout(t)?;
        let drop = if self.cx.needs_drop(t) { self.entry(Inst::Drop(t)) as *const _ as usize } else { 0 };
        let v: *const VTable<'db> = Box::leak(Box::new(VTable { drop, size: l.size.bytes_usize(), align: l.align.bytes() as usize, ty: t }));
        self.vtables.borrow_mut().insert(t, v);
        Ok(v)
    }
    pub fn leak(&self, b: &[u8]) -> *const u8 { *self.bytes.borrow_mut().entry(b.into()).or_insert_with(|| Box::leak::<'static>(b.to_vec().into_boxed_slice()).as_ptr()) }

    fn push(&self, code: &'db Code<'db>) -> Result<*mut u8, Fault> {
        let at = self.sp.get().next_multiple_of(code.align);
        if at + code.frame > STACK { return Err(Fault::Error("pile épuisée".into())); }
        self.sp.set(at + code.frame);
        Ok(unsafe { self.stack.add(at) })
    }

    /// Exécute `e` jusqu'à son retour, sans récursion de l'hôte pour les appels interprétés.
    fn exec(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8) -> Result<(), Fault> {
        let sp0 = self.sp.get();
        // Deux versions de la boucle : le comptage ne coûte rien quand il est absent.
        let r = if self.ops.get().is_some() { self.exec_inner::<true>(e, args, ret) } else { self.exec_inner::<false>(e, args, ret) };
        self.sp.set(sp0);
        r
    }
    fn exec_inner<const COUNT: bool>(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8) -> Result<(), Fault> {
        unsafe {
            let mut frames: Vec<Frame<'db>> = vec![];
            let mut code = self.code(e)?;
            let mut sp = self.sp.get();
            let mut base = self.push(code)?;
            let mut out = ret;
            for (a, (o, n)) in args.iter().zip(&code.args) { std::ptr::copy(*a, base.add(*o as usize), *n); }
            let mut pc = 0usize;
            let mut message = String::new();
            // Entre dans une fonction ; `$fill` écrit les arguments dans le nouveau cadre.
            macro_rules! enter { ($e:expr, $d:expr, $next:expr, $unwind:expr, $catch:expr, |$nb:ident, $nc:ident| $fill:block) => {{
                let $nc = self.code($e).map_err(|m| self.trace(m, code, &frames))?;
                if self.trace { eprintln!("{}{}", " ".repeat(frames.len()), $nc.name); }
                let dest = $d;
                let old = self.sp.get();
                let $nb = self.push($nc)?;
                $fill
                frames.push(Frame { code, base, sp, ret: out, next: $next, unwind: $unwind, catch: $catch });
                code = $nc; base = $nb; sp = old; out = dest; pc = 0;
            }} }
            macro_rules! raise { ($u:expr) => {{
                let mut u: u32 = $u;
                loop {
                    if u != NONE { pc = u as usize; break; }
                    let Some(f) = frames.pop() else { return Err(Fault::Panic(message)); };
                    self.sp.set(sp);
                    code = f.code; base = f.base; sp = f.sp; out = f.ret;
                    u = f.unwind;
                    if let Some((data, catch)) = f.catch {
                        // `catch_unwind` : on prévient l'appelant par sa fonction de récupération.
                        let payload = Box::into_raw(Box::new(std::mem::take(&mut message))) as *mut u8;
                        let e = &*(catch as *const Entry<'db>);
                        static mut VOID: [u8; 16] = [0; 16];
                        enter!(e, (&raw mut VOID) as *mut u8, f.next, NONE, None, |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut *const u8) = data;
                            *(nb.add(nc.args[1].0 as usize) as *mut *mut u8) = payload;
                        });
                        break;
                    }
                }
            }} }
            loop {
                let op = &code.ops[pc];
                pc += 1;
                if COUNT { self.ops.set(self.ops.get().map(|n| n + 1)); }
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
                        wr(lp(d, base).0, v, if is_cmp(*op) { 1 } else { t.size });
                    }
                    Op::Checked { op, t, u, d, val, flag, a, b } => {
                        let (x, y) = (rd(a, base, t.size), rd(b, base, u.size));
                        let (v, o) = arith(*op, *t, x, y, *u);
                        let d = lp(d, base).0;
                        wr(d.add(*val), v, t.size);
                        *d.add(*flag) = o as u8;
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
                        for i in 0..*count { std::ptr::copy(s, d.add(i * n), *n); }
                    }
                    Op::SetTag { d, tag, variant } => set_tag(lp(d, base).0, tag, *variant),
                    Op::Variant { d, p, tag, discr, size } => {
                        let v = get_variant(lp(p, base).0, tag);
                        wr(lp(d, base).0, match discr { Some(t) => t[v as usize], None => v as u128 }, *size);
                    }
                    Op::Len { d, p, fixed } => { let n = match fixed { Some(n) => *n, None => lp(p, base).1 }; (lp(d, base).0 as *mut usize).write_unaligned(n); }
                    Op::Jump(t) => pc = *t as usize,
                    Op::Switch { a, t, cases, other } => { let x = rd(a, base, t.size); pc = cases.iter().find(|c| trunc(c.0, t.size) == x).map_or(*other, |c| c.1) as usize; }
                    Op::Assert { a, expected, check, unwind } => if (rd(a, base, 1) != 0) != *expected { message = check_message(*check); raise!(*unwind) },
                    Op::Call { e, args, d, next, unwind } => enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                        for (v, (o, n)) in args.iter().zip(&nc.args) { let mut c = 0; std::ptr::copy(src(v, base, &mut c), nb.add(*o as usize), *n); }
                    }),
                    Op::CallPtr { f, args, d, next, unwind } => {
                        let e = &*(rd(f, base, 8) as usize as *const Entry<'db>);
                        enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                            for (v, (o, n)) in args.iter().zip(&nc.args) { let mut c = 0; std::ptr::copy(src(v, base, &mut c), nb.add(*o as usize), *n); }
                        })
                    }
                    Op::CallDyn(y) => {
                        let mut c = 0;
                        let vt = match (&y.args[0], y.by_value) { (Val::P(p), true) => lp(p, base).1, (v, _) => (src(v, base, &mut c) as *const usize).add(1).read_unaligned() };
                        let known = y.seen.borrow().iter().find(|(k, _)| *k == vt).map(|(_, e)| *e);
                        let e = match known {
                            Some(e) => e,
                            None => {
                                let ty = (*(vt as *const VTable<'db>)).ty;
                                let ga = GenericArgs::new_from_iter(y.ga.iter().enumerate().map(|(i, a)| if i == 0 { ty.into() } else { a }));
                                let e = match resolve(&self.cx, y.f, ga).map_err(|m| self.trace(m, code, &frames))? { To::Inst(i) => self.entry(i), _ => return Err(Fault::Error("cible virtuelle native".into())) };
                                y.seen.borrow_mut().push((vt, e));
                                e
                            }
                        };
                        enter!(e, lp(&y.d, base).0, y.next, y.unwind, None, |nb, nc| {
                            for (v, (o, n)) in y.args.iter().zip(&nc.args) { let mut c = 0; std::ptr::copy(src(v, base, &mut c), nb.add(*o as usize), *n); }
                        })
                    }
                    Op::DropAt { e, p, next, unwind } => {
                        let (a, m) = lp(p, base);
                        let e = match e { Some(e) => *e, None => { let d = (*(m as *const VTable<'db>)).drop; if d == 0 { pc = *next as usize; continue; } &*(d as *const Entry<'db>) } };
                        enter!(e, base, *next, *unwind, None, |nb, nc| {
                            let s = nb.add(nc.args[0].0 as usize) as *mut usize;
                            *s = a as usize;
                            if nc.args[0].1 == 16 { *s.add(1) = m; }
                        })
                    }
                    Op::Native { f, args, d } => {
                        let mut c = [0u128; 8];
                        let mut p = [std::ptr::null_mut::<u8>(); 8];
                        for (i, v) in args.iter().enumerate() { p[i] = src(v, base, &mut c[i]) as *mut u8; }
                        f(&p, lp(d, base).0).map_err(|m| self.trace(m, code, &frames))?;
                    }
                    Op::Catch { args, d, next } => {
                        let (f, data, catch) = (rd(&args[0], base, 8), rd(&args[1], base, 8), rd(&args[2], base, 8));
                        // 1 si l'appel panique : écrit d'avance, corrigé au retour normal par `Return`.
                        (lp(d, base).0 as *mut u32).write_unaligned(1);
                        let e = &*(f as usize as *const Entry<'db>);
                        enter!(e, lp(d, base).0, *next, NONE, Some((data as usize as *const u8, catch as usize)), |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut u64) = data as u64;
                        })
                    }
                    Op::Panic { msg, unwind } => { message = msg.clone(); raise!(*unwind) }
                    Op::Return => {
                        std::ptr::copy(base, out, code.ret);
                        let Some(f) = frames.pop() else { return Ok(()) };
                        if f.catch.is_some() { (out as *mut u32).write_unaligned(0); }
                        self.sp.set(sp);
                        code = f.code; base = f.base; sp = f.sp; out = f.ret; pc = f.next as usize;
                    }
                    Op::Resume => raise!(NONE),
                    Op::Unreachable => return Err(self.trace("instruction inatteignable exécutée".into(), code, &frames)),
                    Op::Trap(m) => return Err(self.trace(m.clone(), code, &frames)),
                }
            }
        }
    }
    fn trace(&self, m: String, code: &Code<'db>, frames: &[Frame<'db>]) -> Fault {
        let at: Vec<&str> = std::iter::once(code.name.as_str()).chain(frames.iter().rev().map(|f| f.code.name.as_str())).take(6).collect();
        Fault::Error(format!("{m} [pile : {}]", at.join(" < ")))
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
fn is_cmp(b: Bin) -> bool { matches!(b, Bin::Eq | Bin::Ne | Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge) }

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
fn check_message(c: Check) -> String {
    match c {
        Check::Overflow(b) => format!("débordement ({b:?})"), Check::NegOverflow => "débordement (négation)".into(), Check::Bounds => "indice hors limites".into(),
        Check::DivZero => "division par zéro".into(), Check::RemZero => "reste par zéro".into(),
    }
}
