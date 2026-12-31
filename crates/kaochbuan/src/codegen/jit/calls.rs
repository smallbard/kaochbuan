//! Direct calls between compiled functions. The first arguments and the result go through registers. The caller only
//! prepares the frame; the function that receives it checks that it can run. If not, it does nothing, and the interpreter
//! makes the call. The order of the arguments in the frame decides everything, see `Entry::shape`.
use std::mem::offset_of;

use cranelift_codegen::ir::{self, AbiParam, InstBuilder, Value, condcodes::IntCC, types::*};

use super::{CallConv, DONE, Gen, MEM, Thread, int, suspend};
use crate::{codegen::bytecode::*, runtime::stacks::MARGIN};

/// Entry of the machine code when it is called directly: negative, unlike those of the interpreter.
const DIRECT: i64 = -1i32 as u32 as i64;
/// Registers of the processor left for the arguments.
const REGISTERS: usize = 3;

/// Piece of an argument in a register: argument, position inside, position in the frame, size.
#[derive(Clone, Copy)]
pub(super) struct Part {
    arg: usize,
    pub inside: u32,
    at: u32,
    size: u32,
}
/// The pieces of the arguments that go through registers.
pub(super) fn parts(args: &[(u32, usize)]) -> Vec<Part> {
    let mut out = vec![];
    for (arg, (at, n)) in args.iter().enumerate() {
        let sizes: &[u32] = match n {
            1 | 2 | 4 | 8 => &[*n as u32],
            16 => &[8, 8],
            _ => continue,
        };
        if out.len() + sizes.len() <= REGISTERS {
            for (i, size) in sizes.iter().enumerate() {
                let inside = i as u32 * 8;
                out.push(Part { arg, inside, at: at + inside, size: *size });
            }
        }
    }
    out
}
/// The frame, the entry and the thread, then the arguments. In return: how it ended, then the result if a register is
/// enough, or `Code::home` if the interpreter must continue.
pub(super) fn signature(args: &[(u32, usize)]) -> ir::Signature {
    let mut s = ir::Signature::new(CallConv::SystemV);
    s.params.extend([AbiParam::new(I64), AbiParam::new(I32), AbiParam::new(I64)]);
    s.params.extend(parts(args).iter().map(|_| AbiParam::new(I64)));
    s.returns.extend([AbiParam::new(I32), AbiParam::new(I64)]);
    s
}

/// Function to call: known, or read at run time and with a shape to check.
pub(super) enum Who<'db> {
    Known(&'db Entry<'db>),
    Read(Value),
}
/// What a call becomes: its continuation, and the instruction `pc` for the interpreter, with the registers alive before.
pub(super) struct After<'a> {
    pub next: ir::Block,
    pub live: &'a [u32],
    pub pc: usize,
    /// Leaves everything to the interpreter.
    pub slow: ir::Block,
}

impl<'db> Gen<'_, 'db> {
    /// Start of the machine code called directly: `to`, and what is alive there.
    pub(super) fn arrive(&mut self, (to, live): &(ir::Block, Vec<u32>)) {
        let t = self.ctx;
        let base = self.base;
        if let Some(end) = self.sp {
            let stop = self.b.create_block();
            self.b.set_cold_block(stop);
            let max = self.b.ins().load(I64, MEM, t, offset_of!(Thread, stacks.end) as i32);
            let full = self.b.ins().icmp(IntCC::UnsignedGreaterThan, end, max);
            self.unless(full, stop);
            let low = self.b.ins().load(I64, MEM, t, offset_of!(Thread, stacks.low) as i32);
            let host = self.b.ins().get_stack_pointer(I64);
            let deep = self.b.ins().icmp(IntCC::UnsignedLessThan, host, low);
            self.unless(deep, stop);
            let a = self.c(self.waiting as i64);
            let w = self.b.ins().load(I64, MEM, a, 0);
            self.unless(w, stop);
            let here = self.b.current_block().expect("block");
            self.b.switch_to_block(stop);
            let r = self.b.ins().iconst(I32, REFUSED as i64);
            let z = self.c(0);
            self.b.ins().return_(&[r, z]);
            self.b.switch_to_block(here);
        }
        // In the variable of the register if it is the same one, otherwise at its place in the frame.
        let given = std::mem::take(&mut self.given);
        let mut known = vec![];
        for (p, v) in given {
            let v = self.fit(v, int(p.size as usize).expect("integer"));
            if self.vars.get(&p.at).is_some_and(|x| x.0 == p.size) {
                self.set(p.at, p.size, v);
                known.push(p.at);
            } else {
                self.b.ins().store(MEM, v, base, p.at as i32);
            }
        }
        for at in live {
            if !known.contains(at) {
                self.fill(*at);
            }
        }
        self.b.ins().jump(*to, &[]);
    }
    /// Can the program continue after this call? If not, it is a panic: the interpreter makes it.
    pub(super) fn returns(&self, op: &Op<'db>) -> bool {
        match op {
            Op::Call { next, .. } | Op::CallPtr { next, .. } | Op::DropAt { next, .. } => !self.never[*next as usize],
            Op::CallDyn(y) => !self.never[y.next as usize],
            _ => false,
        }
    }
    /// The frames of the callees start after this one, which is always in the stack and aligned. A function that calls nothing does
    /// not need it, and has nothing to check on arrival.
    pub(super) fn find_stack(&mut self, code: &[Vec<Op<'db>>]) {
        let calls =
            |op: &Op<'db>| self.returns(op) || matches!(op, Op::Native { direct: None | Some(Direct::Call(..)), .. });
        // A small frame fits in what always remains.
        if self.frame <= MARGIN / 2 && !code.iter().flatten().any(calls) {
            return;
        }
        self.sp = Some(self.addi(self.base, self.frame.next_multiple_of(16)));
    }
    /// The machine will use the stack: it must know where this frame ends. The machine code itself does not read it.
    pub(super) fn settle_stack(&mut self) {
        if let Some(sp) = self.sp {
            self.b.ins().store(MEM, sp, self.ctx, offset_of!(Thread, stacks.sp) as i32);
        }
    }
    /// The result, if it goes through a register; it is also in the frame, for the interpreter.
    pub(super) fn result(&mut self) -> Value {
        if int(self.ret).is_none() {
            return self.c(0);
        }
        let v = self.get(0, self.ret as u32);
        self.wide(v, false)
    }

    /// Direct call of a compiled function; `vals`: its arguments, the missing ones are zero.
    pub(super) fn direct(
        &mut self,
        who: Who<'db>,
        args: &[(u32, usize)],
        ret: usize,
        vals: &[Val],
        d: Option<&Lp>,
        after: &After<'_>,
    ) {
        let at = self.sp.expect("a function that calls");
        self.start(
            who,
            args,
            ret,
            after,
            |g, i, p| match vals.get(i) {
                Some(v) => match p {
                    Some(p) => g.part(v, p.inside, p.size),
                    None => {
                        g.copy_out(at, args[i].0, v, args[i].1);
                        None
                    }
                },
                None => {
                    let z = g.c(0);
                    if p.is_none() {
                        g.b.ins().store(MEM, z, at, args[i].0 as i32);
                    }
                    Some(z)
                }
            },
            d,
        );
    }
    /// Piece of a value.
    fn part(&mut self, v: &Val, inside: u32, n: u32) -> Option<Value> {
        let o = inside as usize;
        let t = int(n as usize)?;
        Some(match v {
            Val::C(c) => self.k(t, c.get() >> (o * 8)),
            Val::P(p) => self.read(p, o, n),
            Val::M(m) => self.val(&Val::M(m.wrapping_add(o)), n),
        })
    }
    /// `fill` gives a piece of an argument, or writes the whole argument in the frame if it goes through the memory.
    pub(super) fn start(
        &mut self,
        who: Who<'db>,
        args: &[(u32, usize)],
        ret: usize,
        after: &After<'_>,
        mut fill: impl FnMut(&mut Self, usize, Option<Part>) -> Option<Value>,
        d: Option<&Lp>,
    ) {
        // More than what is always free after the frames.
        if args.iter().any(|(o, n)| *o as usize + n > MARGIN / 2) {
            self.b.ins().jump(after.slow, &[]);
            return;
        }
        let (f, read) = match who {
            Who::Known(e) => {
                let a = self.c(&raw const e.door as i64);
                (self.b.ins().load(I64, MEM, a, 0), None)
            }
            Who::Read(e) => (self.b.ins().load(I64, MEM, e, offset_of!(Entry<'db>, door) as i32), Some(e)),
        };
        if let Some(e) = read {
            let s = self.b.ins().load(I64, MEM, e, offset_of!(Entry<'db>, digest) as i32);
            let want = self.c(shape(args, ret) as i64);
            let other = self.b.ins().icmp(IntCC::NotEqual, s, want);
            self.unless(other, after.slow);
        }
        let (t, base) = (self.ctx, self.sp.expect("a function that calls"));
        // The result goes to an address computed before the call.
        let out = d.filter(|d| !d.steps.is_empty()).map(|d| self.addr(d).0);
        let which = self.b.ins().iconst(I32, DIRECT);
        let mut given = vec![base, which, t];
        let parts = parts(args);
        for i in (0..args.len()).filter(|i| !parts.iter().any(|p| p.arg == *i)) {
            fill(self, i, None);
        }
        for p in parts {
            let v = fill(self, p.arg, Some(p)).expect("piece of an argument");
            given.push(self.wide(v, false));
        }
        let s = self.b.import_signature(signature(args));
        let i = self.b.ins().call_indirect(s, f, &given);
        let r = self.b.inst_results(i).to_vec();
        let (done, held) = (self.b.create_block(), self.b.create_block());
        let ok = self.b.ins().icmp_imm_u(IntCC::Equal, r[0], DONE as i64);
        self.b.ins().brif(ok, done, &[], held, &[]);
        self.b.set_cold_block(held);
        self.b.switch_to_block(held);
        let refused = self.b.ins().icmp_imm_u(IntCC::Equal, r[0], REFUSED as i64);
        self.unless(refused, after.slow);
        let to = match (out, d) {
            (Some(a), _) => a,
            (None, Some(d)) => {
                let b = self.base;
                self.addi(b, d.base as usize)
            }
            _ => self.base,
        };
        self.call(suspend as *const () as usize, &[t, r[1], r[0], base, to], None);
        self.hand_over(after.live, after.pc);
        self.b.switch_to_block(done);
        if let Some(d) = d {
            match (int(ret), out) {
                (Some(k), None) => {
                    let v = self.fit(r[1], k);
                    self.set(d.base, ret as u32, v);
                }
                (Some(k), Some(a)) => {
                    let v = self.fit(r[1], k);
                    self.b.ins().store(MEM, v, a, 0);
                }
                _ => self.copy_in(out.map_or(Ok(d.base), Err), base, ret),
            }
        }
        self.b.ins().jump(after.next, &[]);
    }
}

#[cfg(test)]
mod tests {
    use super::{super::build, *};
    use crate::codegen::values::{Kind, Num};

    /// How it ended, and the register of the result.
    #[repr(C)]
    #[derive(Debug, PartialEq)]
    struct End(u32, u64);

    fn reg(base: u32) -> Lp {
        Lp { base, steps: [].into() }
    }
    /// Calls directly a function with this frame, that adds its arguments: 8 bytes at 16, a pair at 32, 2 bytes at 48,
    /// 8 bytes at 56, which no longer has a register.
    fn call(frame: usize, end: usize) -> (End, u64) {
        let t = |size| Num { kind: Kind::U, size };
        let add = |b: u32| Op::Bin {
            op: crate::il::Bin::Add,
            t: t(8),
            u: t(8),
            d: reg(0),
            a: Val::P(reg(0)),
            b: Val::P(reg(b)),
        };
        let ops = vec![
            Op::Copy { d: reg(0), s: Val::P(reg(16)), n: 8 },
            add(32),
            add(40),
            Op::Conv { from: t(2), to: t(8), d: reg(64), a: Val::P(reg(48)) },
            add(64),
            add(56),
            Op::Return,
        ];
        let locals = vec![(0, 8), (16, 8), (32, 16), (48, 2), (56, 8), (64, 8)];
        let ir = Ir { blocks: vec![ops], locals, frame, roots: vec![], inlined: vec![], weight: 0 };
        let args = vec![(16, 8), (32, 16), (48, 2), (56, 8)];
        let code = Code { opt: Some(Box::new(ir)), frame, align: 16, args, ret: 8, ..Default::default() };
        let quiet = 0u64;
        let at = &raw const quiet as usize;
        let done = build(&code, at, at).expect("translated").take(true).expect("compiled");
        let Op::Jit { f, .. } = done.ops[0] else { panic!("entry expected") };
        let mut thread = [0usize; 64];
        thread[offset_of!(Thread, stacks.end) / 8] = end;
        let mut memory = [0u128; 8];
        let at = memory.as_mut_ptr().cast::<u8>();
        unsafe {
            // The caller writes in the frame what has no register.
            at.add(48).cast::<u16>().write(1000);
            at.add(56).cast::<u64>().write(10_000);
            let f: extern "C" fn(*mut u8, u32, *mut usize, u64, u64, u64) -> End = std::mem::transmute(f);
            let r = f(at, DIRECT as u32, thread.as_mut_ptr(), 1, 10, 100);
            (r, at.cast::<u64>().read())
        }
    }
    #[test]
    fn arrival() {
        // The result is in the register and in the frame.
        assert_eq!(call(128, 0), (End(DONE, 11_111), 11_111));
        // A large frame looks at what remains of the stack, even if the function calls nothing.
        assert_eq!(call(MARGIN, 0), (End(REFUSED, 0), 0));
        assert_eq!(call(MARGIN, usize::MAX), (End(DONE, 11_111), 11_111));
    }
    #[test]
    fn registers() {
        let of = |args: &[(u32, usize)]| parts(args).iter().map(|p| (p.arg, p.at, p.size)).collect::<Vec<_>>();
        assert_eq!(of(&[(0, 4), (8, 24), (32, 16), (48, 1)]), [(0, 0, 4), (2, 32, 8), (2, 40, 8)]);
        // A pair that does not fit whole leaves its place to the next ones.
        assert_eq!(of(&[(0, 8), (8, 8), (16, 16), (32, 2)]), [(0, 0, 8), (1, 8, 8), (3, 32, 2)]);
        assert_eq!(of(&[(0, 0), (0, 3)]), []);
        assert_eq!(refuse(), REFUSED);
    }
}
