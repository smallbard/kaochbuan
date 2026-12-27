//! Constants and statics: evaluated once, at an address that no longer changes.
use std::collections::HashMap;

use hir_def::DefWithBodyId;

use crate::{
    Res,
    codegen::bytecode::Entry,
    il::{Inst, RET},
    runtime::{
        machine::{Fault, Key, Machine, layout},
        sync::Table,
    },
};

#[derive(Default)]
pub struct Constants<'db> {
    values: Table<HashMap<Inst<'db>, *mut u8>>,
    /// Initial state of the statics, to run `main` again.
    initial: Table<Vec<(*mut u8, Box<[u8]>)>>,
    /// Constants being evaluated.
    evaluating: Table<Vec<Inst<'db>>>,
}
impl<'db> Constants<'db> {
    /// Address of a value already computed.
    pub fn get(&self, i: &Inst<'db>) -> Option<*mut u8> {
        self.values.borrow().get(i).copied()
    }
    /// Values already computed, and their addresses.
    pub fn all(&self) -> Vec<(Inst<'db>, *mut u8)> {
        self.values.borrow().iter().map(|(i, p)| (*i, *p)).collect()
    }
    /// Goes through the constants already computed, without copying their list.
    pub fn each(&self, f: impl FnMut(&Inst<'db>)) {
        self.values.borrow().keys().for_each(f);
    }
    pub fn retain(&self, keep: impl Fn(&Inst<'db>) -> bool) {
        self.values.borrow_mut().retain(|i, _| keep(i));
    }
    /// Puts the statics back in their initial state.
    pub fn rewind(&self) {
        for (p, b) in self.initial.borrow().iter() {
            unsafe {
                std::ptr::copy_nonoverlapping(b.as_ptr(), *p, b.len());
            }
        }
    }
}

impl<'db> Machine<'db> {
    /// Evaluates a constant only once; its address no longer changes.
    pub fn constant(&self, i: Inst<'db>) -> Res<*mut u8> {
        self.cx.rec.push(|| crate::reload::depend::Raw::Value(i));
        self.locked(|| {
            let known = self.constants.values.borrow().get(&i).copied();
            known.map_or_else(|| self.evaluate(i), Ok)
        })
    }
    fn evaluate(&self, i: Inst<'db>) -> Res<*mut u8> {
        // A badly resolved constant would ask for itself endlessly.
        if self.constants.evaluating.borrow().contains(&i) {
            return Err(format!("constant {} depends on itself", self.constant_name(&i)));
        }
        self.constants.evaluating.borrow_mut().push(i);
        let r = self.evaluate_alone(i);
        self.constants.evaluating.borrow_mut().pop();
        r
    }
    fn constant_name(&self, i: &Inst<'db>) -> String {
        match i {
            Inst::Const(c, a) => format!(
                "{}{a:?}",
                hir_def::signatures::ConstSignature::of(self.cx.db, *c).name.as_ref().map_or("_", |n| n.as_str())
            ),
            i => self.name(i),
        }
    }
    fn evaluate_alone(&self, i: Inst<'db>) -> Res<*mut u8> {
        let e = self.entry(i);
        // A static has its address before being translated: its body can contain it, or name another static that does.
        let early = if let Inst::Static(s) = i {
            let b = self.body(Key::Item(DefWithBodyId::StaticId(s).into()));
            let l = self.cx.layout(b.as_ref().as_ref().map_err(Clone::clone)?.locals[RET as usize])?;
            let p =
                unsafe { std::alloc::alloc_zeroed(layout(l.size.bytes_usize(), (l.align.bytes() as usize).max(16))) };
            self.constants.values.borrow_mut().insert(i, p);
            Some(p)
        } else {
            None
        };
        let r = self.fill(i, e, early);
        if r.is_err() && early.is_some() {
            self.constants.values.borrow_mut().remove(&i);
        }
        r
    }
    fn fill(&self, i: Inst<'db>, e: &'db Entry<'db>, early: Option<*mut u8>) -> Res<*mut u8> {
        let c = self.code(e)?;
        let p = early.unwrap_or_else(|| unsafe { std::alloc::alloc_zeroed(layout(c.ret, c.align)) });
        let frame = c.keep.then(|| unsafe { std::alloc::alloc_zeroed(layout(c.frame, c.align)) });
        self.exec_in(e, &[], p, frame).map_err(|f| match f {
            Fault::Panic(m) => format!("panic in a constant: {m}"),
            Fault::Error(m) => m,
            Fault::Exit(_) => "exit during a constant".into(),
        })?;
        if self.live
            && let Inst::Static(_) = i
        {
            self.constants.initial.borrow_mut().push((p, unsafe { std::slice::from_raw_parts(p, c.ret) }.into()));
        }
        self.constants.values.borrow_mut().insert(i, p);
        Ok(p)
    }
}
