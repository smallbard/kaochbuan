//! Floating-point numbers stay in the registers of their own: going through an integer register and back costs more
//! than an addition.
use std::collections::{BTreeMap, BTreeSet};

use cranelift_codegen::ir::{InstBuilder, InstructionData, MemFlagsData, Opcode, Type, Value, types::*};

use super::{Gen, Ir, Kind, MEM, Num, Op, Val, int};
use crate::codegen::opt::{A, accesses};

/// Type of a floating-point number of this size.
pub(super) fn of(n: u32) -> Type {
    if n == 4 { F32 } else { F64 }
}

impl Ir<'_> {
    /// Registers more often computed as floating-point numbers than as anything else.
    pub(super) fn floats(&mut self) -> BTreeSet<u32> {
        let mut score: BTreeMap<u32, i32> = BTreeMap::new();
        for op in self.blocks.iter_mut().flatten() {
            let f = |t: Num| t.kind == Kind::F && matches!(t.size, 4 | 8);
            // Reads, then writes.
            let (r, w) = match op {
                Op::Copy { .. } => continue,
                Op::Bin { op, t, .. } => (f(*t), f(*t) && !op.is_cmp()),
                Op::Conv { from, to, .. } => (f(*from), f(*to)),
                _ => (false, false),
            };
            for a in accesses(op) {
                let (p, yes) = match a {
                    A::Read(Val::P(p), _) => (p, r),
                    A::Write(p, _) => (p, w),
                    _ => continue,
                };
                if p.steps.is_empty() {
                    *score.entry(p.base).or_default() += if yes { 1 } else { -1 };
                }
            }
        }
        score.into_iter().filter(|s| s.1 > 0).map(|s| s.0).collect()
    }
}

impl Gen<'_, '_> {
    /// The floating-point number whose bits these are, if it is at hand; otherwise the value itself.
    pub(super) fn raw(&self, x: Value) -> Value {
        let dfg = &self.b.func.dfg;
        if let Some(i) = dfg.value_def(x).inst()
            && let InstructionData::LoadNoOffset { opcode: Opcode::Bitcast, arg, .. } = dfg.insts[i]
            && matches!(dfg.value_type(arg), F32 | F64)
        {
            return arg;
        }
        x
    }
    pub(super) fn float(&mut self, x: Value) -> Value {
        let x = self.raw(x);
        match self.b.func.dfg.value_type(x) {
            I32 => self.b.ins().bitcast(F32, MemFlagsData::new(), x),
            I64 => self.b.ins().bitcast(F64, MemFlagsData::new(), x),
            _ => x,
        }
    }
    pub(super) fn bits(&mut self, x: Value) -> Value {
        match self.b.func.dfg.value_type(x) {
            F32 => self.b.ins().bitcast(I32, MemFlagsData::new(), x),
            F64 => self.b.ins().bitcast(I64, MemFlagsData::new(), x),
            _ => x,
        }
    }
    /// Floating-point operand, read directly from the memory if it is there.
    pub(super) fn operand(&mut self, v: &Val, n: u32) -> Value {
        let t = of(n);
        match v {
            Val::P(p) if !p.steps.is_empty() => {
                let a = self.addr(p).0;
                self.b.ins().load(t, MEM, a, 0)
            }
            Val::P(p) if self.overlaps(p.base, n).is_empty() => self.b.ins().load(t, MEM, self.base, p.base as i32),
            v => {
                let x = self.val(v, n);
                self.float(x)
            }
        }
    }
    /// Type in which a piece of a copy goes to the frame position `at`.
    pub(super) fn piece(&self, at: Option<u32>, n: u32) -> Option<Type> {
        match at {
            Some(at) if self.floats.contains(&at) && self.vars.get(&at).is_some_and(|v| v.0 == n) => Some(of(n)),
            _ => super::reg(n as usize),
        }
    }
    pub(super) fn is_float(&self, at: u32) -> bool {
        debug_assert!(!self.floats.contains(&at) || self.vars.get(&at).is_none_or(|v| int(v.0 as usize).is_some()));
        self.floats.contains(&at)
    }
}
