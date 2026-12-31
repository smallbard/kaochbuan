//! Reads and writes that do not have the size of the variable that holds the register. Through the memory, the processor
//! would wait for the end of a small write before a larger read.
use cranelift_codegen::ir::{InstBuilder, Value, types::*};

use super::{Gen, int, vectors::lanes};

impl Gen<'_, '_> {
    /// Variable that contains all these bytes: its position and its size.
    fn holder(&self, at: u32, n: u32) -> Option<(u32, u32)> {
        let (o, (m, _)) = self.vars.range(..=at).next_back()?;
        // A vector only gives whole lanes.
        (at + n <= o + m && (*m < 16 || (at - o).is_multiple_of(n))).then_some((*o, *m))
    }
    /// Are all these bytes in variables, cut in halves at most?
    fn held(&self, at: u32, n: u32) -> bool {
        self.holder(at, n).is_some() || n > 1 && self.held(at, n / 2) && self.held(at + n / 2, n / 2)
    }
    /// `None`: at least one byte is only in memory.
    pub(super) fn get_part(&mut self, at: u32, n: u32) -> Option<Value> {
        if let Some((o, m)) = self.holder(at, n) {
            let v = self.get(o, m);
            if m == n {
                return Some(v);
            }
            let t = int(n as usize)?;
            if m == 16 {
                let v = self.view(v, lanes(t));
                return Some(self.b.ins().extractlane(v, ((at - o) / n) as u8));
            }
            let v = self.wide(v, false);
            let by = self.c((at - o) as i64 * 8);
            let v = self.b.ins().ushr(v, by);
            return Some(self.fit(v, t));
        }
        if !self.held(at, n) {
            return None;
        }
        let (lo, hi) = (self.get(at, n / 2), self.get(at + n / 2, n / 2));
        if n == 16 {
            let v = self.b.ins().scalar_to_vector(I64X2, lo);
            let v = self.b.ins().insertlane(v, hi, 1);
            return Some(self.view(v, I8X16));
        }
        let (lo, hi) = (self.wide(lo, false), self.wide(hi, false));
        let by = self.c(n as i64 * 4);
        let hi = self.b.ins().ishl(hi, by);
        let v = self.b.ins().bor(lo, hi);
        Some(self.fit(v, int(n as usize)?))
    }
    /// False if at least one byte is only in memory: nothing is done.
    pub(super) fn set_part(&mut self, at: u32, n: u32, x: Value) -> bool {
        if let Some((o, m)) = self.holder(at, n) {
            if m == n {
                self.set(o, m, x);
                return true;
            }
            let v = self.get(o, m);
            let v = if m == 16 {
                let t = lanes(int(n as usize).expect("lane"));
                let v = self.view(v, t);
                let v = self.b.ins().insertlane(v, x, ((at - o) / n) as u8);
                self.view(v, I8X16)
            } else {
                let by = (at - o) * 8;
                let (v, x) = (self.wide(v, false), self.wide(x, false));
                let hole = self.c(!(((1u64 << (n * 8)) - 1) << by) as i64);
                let v = self.b.ins().band(v, hole);
                let by = self.c(by as i64);
                let x = self.b.ins().ishl(x, by);
                let v = self.b.ins().bor(v, x);
                self.fit(v, int(m as usize).expect("integer"))
            };
            self.set(o, m, v);
            return true;
        }
        if !self.held(at, n) {
            return false;
        }
        let half = int(n as usize / 2).expect("half");
        let (lo, hi) = if n == 16 {
            let v = self.view(x, I64X2);
            (self.b.ins().extractlane(v, 0), self.b.ins().extractlane(v, 1))
        } else {
            let v = self.wide(x, false);
            let by = self.c(n as i64 * 4);
            let hi = self.b.ins().ushr(v, by);
            (self.fit(v, half), self.fit(hi, half))
        };
        self.set(at, n / 2, lo);
        self.set(at + n / 2, n / 2, hi);
        true
    }
}
