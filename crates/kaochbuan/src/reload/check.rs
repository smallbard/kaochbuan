//! Control of `depend`, with `KAO_CHECK=1`: translates again all that was kept, and compares.
//!
//! A forgotten dependency would leave old code in place without a word. This takes as long as a complete translation: it
//! is meant for the tests, and for a doubt.
use std::{
    collections::{BTreeMap, HashMap},
    hash::{DefaultHasher, Hash, Hasher},
};

use crate::{
    Res,
    codegen::{
        bytecode::{Code, Entry, Lp, Op, VTable, Val},
        generate::{field_off, tag_of},
        values::get_variant,
    },
    il::{Inst, RET},
    reload::prepare::Prints,
    runtime::machine::{Key, Machine},
};
use hir_def::{AdtId, DefWithBodyId};
use hir_ty::next_solver::{Ty, TyKind};
use rustc_type_ir::inherent::{GenericArgs as _, IntoKind};

/// Replaces the addresses by what is there: two machines do not put things in the same place.
struct Names<'a, 'db> {
    pr: Prints<'a, 'db>,
    at: BTreeMap<usize, (usize, char, u64)>,
}
impl<'db> Names<'_, 'db> {
    fn number(&mut self, v: u128, h: &mut DefaultHasher) {
        if v >> 64 != 0 {
            self.number(v & u64::MAX as u128, h);
            self.number(v >> 64, h);
            return;
        }
        let a = v as usize;
        if v >> 64 == 0 && (0x5000_0000_0000..0x8000_0000_0000).contains(&a) {
            if let Some(e) = crate::runtime::ffi::entry_of::<'db>(a) {
                let n = self.pr.inst(&e.inst);
                ('p', n).hash(h);
                return;
            }
            if let Some((s, (len, k, id))) = self.at.range(..=a).next_back()
                && a < s + (*len).max(1)
            {
                let (k, id, off) = (*k, *id, a - s);
                (k, id, off).hash(h);
                return;
            }
            0xdeadu32.hash(h);
            return;
        }
        v.hash(h);
    }
    fn lp(&mut self, p: &Lp, h: &mut DefaultHasher) {
        format!("{p:?}").hash(h);
    }
    fn val(&mut self, v: &Val, h: &mut DefaultHasher) {
        match v {
            Val::P(p) => self.lp(p, h),
            Val::C(c) => self.number(c.get(), h),
            Val::M(p) => {
                'm'.hash(h);
                self.number(*p as usize as u128, h);
            }
        }
    }
    fn vals(&mut self, v: &[Val], h: &mut DefaultHasher) {
        for v in v {
            self.val(v, h);
        }
    }
    fn call(&mut self, e: &Entry<'db>, h: &mut DefaultHasher) {
        let n = self.pr.inst(&e.inst);
        n.hash(h);
    }
    fn op(&mut self, o: &Op<'db>, h: &mut DefaultHasher) {
        std::mem::discriminant(o).hash(h);
        match o {
            Op::Copy { d, s, n } => {
                self.lp(d, h);
                self.val(s, h);
                n.hash(h);
            }
            Op::Addr { d, p, fat } => {
                self.lp(d, h);
                self.lp(p, h);
                fat.hash(h);
            }
            Op::Bin { op, t, u, d, a, b } => {
                format!("{op:?}{t:?}{u:?}").hash(h);
                self.lp(d, h);
                self.val(a, h);
                self.val(b, h);
            }
            Op::Checked { op, t, u, f, d, a, b } => {
                format!("{op:?}{t:?}{u:?}").hash(h);
                self.lp(f, h);
                self.lp(d, h);
                self.val(a, h);
                self.val(b, h);
            }
            Op::BytesEq { d, a, b, len } => {
                len.hash(h);
                self.lp(d, h);
                self.val(a, h);
                self.val(b, h);
            }
            Op::Un { op, t, d, a } => {
                format!("{op:?}{t:?}").hash(h);
                self.lp(d, h);
                self.val(a, h);
            }
            Op::Conv { from, to, d, a } => {
                format!("{from:?}{to:?}").hash(h);
                self.lp(d, h);
                self.val(a, h);
            }
            Op::Fatten { d, s, meta } => {
                self.lp(d, h);
                self.val(s, h);
                self.number(*meta as u128, h);
            }
            Op::Repeat { d, s, n, count } => {
                (n, count).hash(h);
                self.lp(d, h);
                self.val(s, h);
            }
            Op::SetTag { d, tag, variant } => {
                format!("{tag:?}{variant}").hash(h);
                self.lp(d, h);
            }
            Op::Variant { d, p, tag, discr, size } => {
                format!("{tag:?}{discr:?}{size}").hash(h);
                self.lp(d, h);
                self.lp(p, h);
            }
            Op::Len { d, p, fixed } => {
                fixed.hash(h);
                self.lp(d, h);
                self.lp(p, h);
            }
            Op::Load { d, p, n } => {
                n.hash(h);
                self.lp(d, h);
                self.val(p, h);
            }
            Op::Store { p, s, n } => {
                n.hash(h);
                self.val(p, h);
                self.val(s, h);
            }
            Op::Switch { a, t, cases, other } => {
                format!("{t:?}{cases:?}{other}").hash(h);
                self.val(a, h);
            }
            Op::Assert { a, expected, fail } => {
                (expected, fail).hash(h);
                self.val(a, h);
            }
            Op::Call { e, args, sizes, d, ret, next, unwind } => {
                (sizes, ret, next, unwind).hash(h);
                self.call(e, h);
                self.vals(args, h);
                self.lp(d, h);
            }
            Op::CallPtr { f, args, sizes, d, ret, next, unwind, .. } => {
                (sizes, ret, next, unwind).hash(h);
                self.val(f, h);
                self.vals(args, h);
                self.lp(d, h);
            }
            Op::CallDyn(y) => {
                (&y.sizes, y.ret, y.by_value, y.next, y.unwind).hash(h);
                self.pr.body(y.f.into()).hash(h);
                for t in y.ga.iter().filter_map(|a| a.ty()) {
                    self.pr.ty(t).hash(h);
                }
                self.vals(&y.args, h);
                self.lp(&y.d, h);
            }
            Op::DropAt { e, p, next, unwind } => {
                (next, unwind).hash(h);
                if let Some(e) = e {
                    self.call(e, h);
                }
                self.lp(p, h);
            }
            Op::Native { args, sizes, d, ret, .. } => {
                (sizes, ret).hash(h);
                self.vals(args, h);
                self.lp(d, h);
            }
            Op::Catch { args, d, next } => {
                next.hash(h);
                self.vals(args, h);
                self.lp(d, h);
            }
            Op::Raise { a, unwind } => {
                unwind.hash(h);
                self.val(a, h);
            }
            Op::Trap(m) => m.is_empty().hash(h),
            Op::Jump(t) | Op::Loop(t) => t.hash(h),
            _ => {}
        }
    }
}
impl<'a, 'db> Names<'a, 'db> {
    fn new(m: &'a Machine<'db>) -> Self {
        let mut n = Names { pr: Prints::new(m), at: BTreeMap::new() };
        for (i, p) in m.constants.all() {
            let len = m.entries.borrow().get(&i).and_then(|e| e.code.get()).map_or(1, |c| c.ret);
            let id = n.pr.inst(&i);
            n.at.insert(p as usize, (len, 'c', id));
        }
        for (t, p) in m.vtables.borrow().iter() {
            let id = n.pr.ty(*t);
            n.at.insert(*p as usize, (size_of::<VTable>(), 'v', id));
        }
        for (t, p) in m.type_ids.borrow().iter() {
            let id = n.pr.ty(*t);
            n.at.insert(*p, (1, 't', id));
        }
        for (b, p) in m.bytes.borrow().iter() {
            if !b.is_empty() {
                n.at.insert(*p as usize, (b.len(), 'b', crate::front::project::digest(b)));
            }
        }
        for (o, e, p) in m.locations.places() {
            let mut h = DefaultHasher::new();
            (n.pr.body(o), format!("{e:?}")).hash(&mut h);
            n.at.insert(p as usize, (32, 'l', h.finish()));
        }
        n
    }
    fn code(&mut self, c: &Code<'db>) -> u64 {
        let mut h = DefaultHasher::new();
        (c.frame, c.align, &c.args, c.ret, &c.locals, &c.starts, c.ops.len()).hash(&mut h);
        for o in &c.ops {
            self.op(o, &mut h);
        }
        h.finish()
    }
    /// Content of a value. The padding and the unions, `MaybeUninit` among them, can hold anything: they are skipped.
    fn value(&mut self, t: Ty<'db>, p: *const u8, h: &mut DefaultHasher) -> Res<()> {
        let m = self.pr.machine();
        let cx = &m.cx;
        let t = cx.norm(t);
        let l = cx.layout(t)?;
        let len = l.size.bytes_usize();
        if len == 0 {
            return Ok(());
        }
        let (variant, count) = match t.kind() {
            TyKind::Adt(a, _) => match a.def_id() {
                AdtId::UnionId(_) => return Ok(()),
                AdtId::StructId(s) => (None, cx.field_count(s.into())),
                AdtId::EnumId(_) => {
                    let v = unsafe { get_variant(p, &tag_of(cx, t, l)?) };
                    v.hash(h);
                    (Some(v), cx.field_count(cx.variant(a.def_id(), Some(v))?))
                }
            },
            TyKind::Tuple(ts) => (None, ts.as_slice().len() as u32),
            TyKind::Closure(_, a) => (None, a.as_closure().upvar_tys().as_slice().len() as u32),
            TyKind::Array(e, n) => {
                let size = cx.size(e)?;
                for i in 0..cx.len(n)? as usize {
                    self.value(e, unsafe { p.add(i * size) }, h)?;
                }
                return Ok(());
            }
            _ => {
                for i in 0..len / 8 {
                    self.number(unsafe { (p as *const u64).add(i).read_unaligned() } as u128, h);
                }
                for i in len / 8 * 8..len {
                    unsafe { *p.add(i) }.hash(h);
                }
                return Ok(());
            }
        };
        for i in 0..count {
            self.value(cx.field_ty(t, variant, i)?, unsafe { p.add(field_off(cx, t, variant, i)?) }, h)?;
        }
        Ok(())
    }
    fn content(&mut self, t: Ty<'db>, p: *const u8) -> Res<u64> {
        let mut h = DefaultHasher::new();
        self.value(t, p, &mut h)?;
        Ok(h.finish())
    }
}

impl<'db> Machine<'db> {
    /// Type of a constant or a static.
    fn type_of(&self, i: &Inst<'db>) -> Res<Ty<'db>> {
        let (k, args) = match *i {
            Inst::Static(s) => (Key::Item(DefWithBodyId::StaticId(s).into()), None),
            Inst::Const(c, a) => (Key::Item(DefWithBodyId::ConstId(c).into()), Some(a)),
            Inst::Inline(o, e, r, a) => (Key::Inline(o, e, r), Some(a)),
            _ => return Err("not a constant".into()),
        };
        let b = self.body(k);
        let t = b.as_ref().as_ref().map_err(Clone::clone)?.locals[RET as usize];
        Ok(match args {
            Some(a) => self.cx.subst(t, a),
            None => self.cx.norm(t),
        })
    }
    /// Functions, constants and types kept by `switch` that a new translation makes differently. No program must be running.
    pub fn check_kept(&self) -> Vec<String> {
        let new = Machine::new(self.cx.db, self.cx.env.krate).live();
        // Machines live as long as the process: what they translate is never freed.
        let new: &Machine<'db> = Box::leak(new);
        new.preparation.activate();
        // Each machine has its own lock.
        self.locked(|| new.locked(|| self.differences(new)))
    }
    fn differences(&self, new: &Machine<'db>) -> Vec<String> {
        let kept: Vec<(Inst<'db>, &'db Entry<'db>)> =
            self.entries.borrow().iter().filter(|(_, e)| e.code.get().is_some()).map(|(i, e)| (*i, *e)).collect();
        let constants = self.constants.all();
        let mut out = vec![];
        let mut again = HashMap::new();
        for (i, _) in &kept {
            match new.code(new.slot(*i)) {
                Ok(c) => {
                    again.insert(*i, c);
                }
                Err(e) => out.push(format!("{}: {e}", self.name(i))),
            }
        }
        let values: Vec<_> = constants.iter().map(|(i, p)| (*i, *p, new.constant(*i))).collect();
        let (mut a, mut b) = (Names::new(self), Names::new(new));
        for (i, e) in &kept {
            let (Some(old), Some(new)) = (e.code.get(), again.get(i)) else { continue };
            // The computation of a constant may have optimized one of them.
            if old.opt.is_none() && new.opt.is_none() && a.code(old) != b.code(new) {
                out.push(format!("code of {}", self.name(i)));
            }
        }
        for (i, p, q) in values {
            let same = new.type_of(&i).and_then(|t| Ok(a.content(t, p)? == b.content(t, q?)?));
            match same {
                Ok(true) => {}
                Ok(false) => out.push(format!("value of {}", self.name(&i))),
                Err(e) => out.push(format!("value of {}: {e}", self.name(&i))),
            }
        }
        for (t, l) in self.cx.layouts.borrow().iter() {
            if new.cx.layout(*t).ok() != Some(*l) {
                out.push(format!("layout of {t:?}"));
            }
        }
        out.sort();
        out
    }
}
