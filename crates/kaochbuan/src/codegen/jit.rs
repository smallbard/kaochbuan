//! Compiles to machine code the functions that are already optimized and still hot, with Cranelift.
//!
//! The compiled code works in the same frame as the interpreter. It calls the other compiled functions
//! directly. For everything else (panic, function not compiled yet, thread switch), it brings the frame up
//! to date, hands over to the interpreter for that instruction, and then resumes through another entry. If
//! direct calls are in progress, each leaves a record (`sync::Rec`) as it withdraws, and the interpreter finds
//! the stack it would have had. Panics and reloading therefore have a single implementation.
mod floats;
mod numbers;
mod parts;
mod vectors;

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    sync::{
        OnceLock,
        atomic::{
            AtomicUsize,
            Ordering::{Acquire, Release},
        },
        mpsc::{Sender, channel},
    },
};

use cranelift_codegen::{
    Context,
    control::ControlPlane,
    ir::{
        self, AbiParam, InstBuilder, MemFlagsData, Type, Value,
        condcodes::{FloatCC, IntCC},
        types::*,
    },
    isa::{CallConv, OwnedTargetIsa},
    settings::{self, Configurable},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};

use crate::{
    codegen::{
        bytecode::*,
        ops::pure,
        opt::{A, accesses, at, base_reads, is_end, lp_of, targets},
        values::{Enc, Kind, Num, Tag, trunc},
    },
    il::{Bin, Un},
    runtime::sync::{Rec, Thread},
};

/// Returned by the machine code when the function is finished, with the result at the start of its frame.
pub const DONE: u32 = u32::MAX;
/// Beyond this, compiling costs more than it gains.
const MAX_OPS: usize = 6000;

fn isa() -> &'static OwnedTargetIsa {
    static ISA: OnceLock<OwnedTargetIsa> = OnceLock::new();
    ISA.get_or_init(|| {
        let mut f = settings::builder();
        for (k, v) in [
            ("opt_level", "speed"),
            ("enable_probestack", "false"),
            ("enable_verifier", if cfg!(debug_assertions) { "true" } else { "false" }),
        ] {
            f.set(k, v).expect("Cranelift setting");
        }
        cranelift_native::builder().expect("supported processor").finish(settings::Flags::new(f)).expect("target")
    })
}
/// Puts the code in an executable area, never freed: a frame can always be using it.
fn install(code: &[u8]) -> Option<usize> {
    unsafe {
        let n = code.len().next_multiple_of(4096);
        let p = libc::mmap(
            std::ptr::null_mut(),
            n,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
        if p == libc::MAP_FAILED {
            return None;
        }
        std::ptr::copy_nonoverlapping(code.as_ptr(), p as *mut u8, code.len());
        (libc::mprotect(p, n, libc::PROT_READ | libc::PROT_EXEC) == 0).then_some(p as usize)
    }
}
fn compile(f: ir::Function) -> Option<usize> {
    let mut cx = Context::for_function(f);
    let c = cx
        .compile(&**isa(), &mut ControlPlane::default())
        .map_err(|e| {
            if std::env::var_os("KAO_JIT_LOG").is_some() {
                eprintln!("jit: {:?}", e.inner);
            }
        })
        .ok()?;
    if !c.buffer.relocs().is_empty() {
        return None;
    }
    install(c.buffer.data())
}
/// Hands the compilation to a separate thread: the program continues meanwhile.
fn submit(f: ir::Function) -> Slot {
    let mut q = QUEUE.lock().unwrap_or_else(|e| e.into_inner());
    // After a `fork`, the thread stayed in the other process.
    let me = std::process::id();
    if q.as_ref().is_some_and(|q| q.0 != me) {
        std::mem::forget(q.take());
    }
    let (_, q) = q.get_or_insert_with(|| {
        let (tx, rx) = channel::<(ir::Function, Slot)>();
        std::thread::Builder::new()
            .name("jit".into())
            .stack_size(64 << 20)
            .spawn(move || {
                for (f, s) in rx {
                    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| compile(f))).ok().flatten();
                    s.store(r.unwrap_or(FAILED), Release);
                    WAITING.fetch_sub(1, Release);
                }
            })
            .expect("compilation thread");
        (me, tx)
    });
    let slot = Slot::default();
    WAITING.fetch_add(1, Release);
    if q.send((f, slot.clone())).is_err() {
        slot.store(FAILED, Release);
        WAITING.fetch_sub(1, Release);
    }
    slot
}
type Queue = (u32, Sender<(ir::Function, Slot)>);
static QUEUE: std::sync::Mutex<Option<Queue>> = std::sync::Mutex::new(None);
static WAITING: AtomicUsize = AtomicUsize::new(0);
/// Waits for the requested compilations: a `fork` would lose them. Also closes their thread.
pub fn settle() {
    while WAITING.load(Acquire) != 0 {
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
    *QUEUE.lock().unwrap_or_else(|e| e.into_inner()) = None;
}

thread_local! { static ERROR: RefCell<Option<String>> = const { RefCell::new(None) }; }
/// Error of a native function called from compiled code.
pub fn error() -> String {
    ERROR.take().unwrap_or_default()
}
extern "C" fn native_op(op: *const Op<'static>, base: *mut u8) -> u8 {
    let Op::Native { f, args, d, .. } = (unsafe { &*op }) else { unreachable!() };
    match unsafe { crate::codegen::ops::native(f, args, d, base) } {
        Ok(()) => 0,
        Err(e) => {
            ERROR.set(Some(e));
            1
        }
    }
}
extern "C" fn pure_op(op: *const Op<'static>, base: *mut u8) {
    unsafe { pure(&*op, base) }
}
/// A direct callee hands over before its end: the interpreter will resume its frame.
extern "C" fn suspend(t: *const Thread, code: *const (), pc: u32, base: *mut u8, sp: usize, out: *mut u8) {
    unsafe { (*t).recs.borrow_mut().push(Rec { code, pc, base, sp, out }) }
}
extern "C" fn copy(d: *mut u8, s: *const u8, n: usize) {
    unsafe { std::ptr::copy(s, d, n) }
}
extern "C" fn fill(d: *mut u8, v: u64, n: usize) {
    unsafe { std::ptr::write_bytes(d, v as u8, n) }
}
extern "C" fn same(x: *const u8, nx: usize, y: *const u8, ny: usize) -> u8 {
    unsafe { (nx == ny && std::slice::from_raw_parts(x, nx) == std::slice::from_raw_parts(y, ny)) as u8 }
}

fn int(n: usize) -> Option<Type> {
    Some(match n {
        1 => I8,
        2 => I16,
        4 => I32,
        8 => I64,
        _ => return None,
    })
}
/// Type of a register: also a vector, whose lanes are bytes outside the operations.
fn reg(n: usize) -> Option<Type> {
    if n == 16 { Some(I8X16) } else { int(n) }
}
const MEM: MemFlagsData = MemFlagsData::new().with_notrap();

/// Exit to the interpreter, then possible continuation in the same block.
struct Gen<'a, 'db> {
    b: FunctionBuilder<'a>,
    base: Value,
    ops: Vec<Op<'db>>,
    /// Registers kept in variables: position → size, variable. The rest is in memory.
    vars: BTreeMap<u32, (u32, Variable)>,
    /// Those that hold a floating-point number.
    floats: BTreeSet<u32>,
    /// Entries of the compiled code: block, and the variables to read again.
    entries: Vec<(ir::Block, Vec<u32>)>,
    waiting: usize,
    epoch: usize,
    /// State of the thread (`sync::Thread`).
    ctx: Value,
    /// The function without its instructions, and what is alive at the entry of each block.
    ir: Ir<'db>,
    tr: crate::codegen::opt::Tracked,
    live: Vec<Vec<u64>>,
    /// Compiled block of each block.
    blocks: Vec<ir::Block>,
    /// Blocks where the interpreter can arrive: their entry instruction, created on demand.
    doors: BTreeMap<u32, usize>,
}
/// Function to call: known, or read at run time and with a shape to check.
enum Who<'db> {
    Known(&'db Entry<'db>),
    Read(Value),
}

impl<'db> Gen<'_, 'db> {
    fn c(&mut self, n: i64) -> Value {
        self.b.ins().iconst(I64, n)
    }
    fn k(&mut self, t: Type, c: u128) -> Value {
        if t == I8X16 {
            let c = self.b.func.dfg.constants.insert(c.to_le_bytes().to_vec().into());
            return self.b.ins().vconst(t, c);
        }
        let c = c as u64 as i64;
        let s = 64 - t.bits();
        self.b.ins().iconst(t, if t == I64 { c } else { ((c << s) as u64 >> s) as i64 })
    }
    fn addi(&mut self, a: Value, n: usize) -> Value {
        if n == 0 {
            a
        } else {
            let n = self.c(n as i64);
            self.b.ins().iadd(a, n)
        }
    }
    fn muli(&mut self, a: Value, n: usize) -> Value {
        match n {
            1 => a,
            n if n.is_power_of_two() => {
                let s = self.c(n.trailing_zeros() as i64);
                self.b.ins().ishl(a, s)
            }
            n => {
                let n = self.c(n as i64);
                self.b.ins().imul(a, n)
            }
        }
    }
    fn overlaps(&self, at: u32, n: u32) -> Vec<(u32, u32, Variable)> {
        self.vars
            .range(at.saturating_sub(16)..at + n)
            .filter(|(o, v)| **o + v.0 > at)
            .map(|(o, v)| (*o, v.0, v.1))
            .collect()
    }
    fn spill(&mut self, at: u32) {
        let v = self.b.use_var(self.vars[&at].1);
        self.b.ins().store(MEM, v, self.base, at as i32);
    }
    fn fill(&mut self, at: u32) {
        let (n, var) = self.vars[&at];
        let t = self.piece(Some(at), n).unwrap();
        let v = self.b.ins().load(t, MEM, self.base, at as i32);
        self.b.def_var(var, v);
    }
    fn flush(&mut self, at: u32, n: u32) {
        for (o, ..) in self.overlaps(at, n) {
            self.spill(o);
        }
    }
    fn reload(&mut self, at: u32, n: u32) {
        for (o, ..) in self.overlaps(at, n) {
            self.fill(o);
        }
    }
    fn get(&mut self, at: u32, n: u32) -> Value {
        if let Some((m, v)) = self.vars.get(&at)
            && *m == n
        {
            let v = self.b.use_var(*v);
            return self.bits(v);
        }
        if let Some(v) = self.get_part(at, n) {
            return v;
        }
        self.flush(at, n);
        self.b.ins().load(reg(n as usize).unwrap(), MEM, self.base, at as i32)
    }
    fn set(&mut self, at: u32, n: u32, x: Value) {
        if let Some((m, v)) = self.vars.get(&at)
            && *m == n
        {
            let v = *v;
            let x = if self.is_float(at) { self.float(x) } else { self.bits(x) };
            self.b.def_var(v, x);
            return;
        }
        if self.set_part(at, n, x) {
            return;
        }
        // Partial write of a variable: the memory must first have the rest.
        for (o, m, _) in self.overlaps(at, n) {
            if o < at || o + m > at + n {
                self.spill(o);
            }
        }
        let x = self.raw(x);
        self.b.ins().store(MEM, x, self.base, at as i32);
        self.reload(at, n);
    }
    /// Address and metadata of a place that is not a tracked register.
    fn addr(&mut self, p: &Lp) -> (Value, Value) {
        let mut m = None;
        let mut a = None;
        for s in p.steps.iter() {
            let here = a;
            let plain = |g: &mut Self| {
                here.unwrap_or_else(|| {
                    let b = g.base;
                    g.addi(b, p.base as usize)
                })
            };
            a = Some(match *s {
                Step::Deref => match here {
                    None => self.get(p.base, 8),
                    Some(a) => self.b.ins().load(I64, MEM, a, 0),
                },
                Step::DerefFat => match here {
                    None => {
                        m = Some(self.get(p.base + 8, 8));
                        self.get(p.base, 8)
                    }
                    Some(a) => {
                        m = Some(self.b.ins().load(I64, MEM, a, 8));
                        self.b.ins().load(I64, MEM, a, 0)
                    }
                },
                Step::Off(o) => {
                    let a = plain(self);
                    self.addi(a, o)
                }
                Step::Index { local, stride } => {
                    let a = plain(self);
                    let i = self.get(local, 8);
                    let i = self.muli(i, stride);
                    self.b.ins().iadd(a, i)
                }
                Step::FromEnd { offset, stride } => {
                    let a = plain(self);
                    let n = m.unwrap_or_else(|| self.c(0));
                    let o = self.c(offset as i64);
                    let i = self.b.ins().isub(n, o);
                    let i = self.muli(i, stride);
                    self.b.ins().iadd(a, i)
                }
                Step::Sub { from, cut, stride } => {
                    let a = plain(self);
                    let n = m.unwrap_or_else(|| self.c(0));
                    let c = self.c(cut as i64);
                    m = Some(self.b.ins().isub(n, c));
                    self.addi(a, from * stride)
                }
                Step::DynOff(o) => {
                    let a = plain(self);
                    let vt = m.unwrap_or_else(|| self.c(0));
                    let al = self.b.ins().load(I64, MEM, vt, 16);
                    let one = self.c(1);
                    let mask = self.b.ins().isub(al, one);
                    let up = self.addi(mask, o);
                    let not = self.b.ins().bnot(mask);
                    let o = self.b.ins().band(up, not);
                    self.b.ins().iadd(a, o)
                }
            });
        }
        let a = a.unwrap_or_else(|| {
            let b = self.base;
            self.addi(b, p.base as usize)
        });
        (a, m.unwrap_or_else(|| self.c(0)))
    }
    fn read(&mut self, p: &Lp, off: usize, n: u32) -> Value {
        if p.steps.is_empty() {
            return self.get(p.base + off as u32, n);
        }
        let a = self.addr(p).0;
        self.b.ins().load(reg(n as usize).unwrap(), MEM, a, off as i32)
    }
    fn write(&mut self, p: &Lp, n: u32, x: Value) {
        if p.steps.is_empty() {
            return self.set(p.base, n, x);
        }
        let a = self.addr(p).0;
        let x = self.raw(x);
        self.b.ins().store(MEM, x, a, 0);
    }
    fn val(&mut self, v: &Val, n: u32) -> Value {
        let t = reg(n as usize).unwrap();
        match v {
            Val::C(c) => self.k(t, c.get()),
            Val::P(p) => self.read(p, 0, n),
            Val::M(p) => {
                let a = self.c(*p as i64);
                self.b.ins().load(t, MEM, a, 0)
            }
        }
    }
    fn call(&mut self, f: usize, args: &[Value], ret: Option<Type>) -> Option<Value> {
        let mut s = ir::Signature::new(CallConv::SystemV);
        s.params.extend(args.iter().map(|a| AbiParam::new(self.b.func.dfg.value_type(*a))));
        s.returns.extend(ret.map(AbiParam::new));
        let s = self.b.import_signature(s);
        let f = self.c(f as i64);
        let i = self.b.ins().call_indirect(s, f, args);
        ret.map(|_| self.b.inst_results(i)[0])
    }
    fn copy(&mut self, d: &Lp, s: &Val, n: usize) {
        let n = if let Val::C(_) = s { n.min(16) } else { n };
        if n == 0 {
            return;
        }
        let slot = |p: &Lp| p.steps.is_empty().then_some(p.base);
        let (to, from) = (slot(d), if let Val::P(p) = s { slot(p) } else { None });
        if n > 64 {
            let src = match s {
                Val::P(p) => {
                    if let Some(b) = from {
                        self.flush(b, n as u32);
                    }
                    self.addr(p).0
                }
                Val::M(p) => self.c(*p as i64),
                Val::C(_) => unreachable!(),
            };
            let dst = self.addr(d).0;
            if let Some(b) = to {
                self.flush(b, n as u32);
            }
            let len = self.c(n as i64);
            self.call(copy as *const () as usize, &[dst, src, len], None);
            if let Some(b) = to {
                self.reload(b, n as u32);
            }
            return;
        }
        // Pieces aligned with the variables of both sides; everything is read before writing.
        let mut parts = vec![];
        let mut o = 0u32;
        while (o as usize) < n {
            let rest = n as u32 - o;
            let exact = [to, from]
                .into_iter()
                .flatten()
                .find_map(|b| self.vars.get(&(b + o)).map(|v| v.0))
                .filter(|k| *k <= rest);
            let k = exact.unwrap_or_else(|| {
                let next = [to, from]
                    .into_iter()
                    .flatten()
                    .filter_map(|b| self.vars.range(b + o + 1..b + n as u32).next().map(|v| *v.0 - b - o))
                    .min()
                    .unwrap_or(rest)
                    .min(rest)
                    .min(8);
                1 << next.ilog2()
            });
            parts.push((o, k));
            o += k;
        }
        let src = match s {
            Val::P(p) if from.is_none() => Some(self.addr(p).0),
            Val::M(p) => Some(self.c(*p as i64)),
            _ => None,
        };
        let vals: Vec<Value> = parts
            .iter()
            .map(|(o, k)| {
                let t = reg(*k as usize).unwrap();
                match (s, src) {
                    (Val::P(_) | Val::M(_), Some(a)) => {
                        let t = self.piece(to.map(|b| b + o), *k).unwrap();
                        self.b.ins().load(t, MEM, a, *o as i32)
                    }
                    (Val::C(c), _) => self.k(t, c.get() >> (o * 8)),
                    _ => self.get(from.unwrap() + o, *k),
                }
            })
            .collect();
        let dst = to.is_none().then(|| self.addr(d).0);
        for ((o, k), v) in parts.into_iter().zip(vals) {
            match dst {
                Some(a) => {
                    let v = self.raw(v);
                    self.b.ins().store(MEM, v, a, o as i32);
                }
                None => self.set(to.unwrap() + o, k, v),
            }
        }
    }
    fn wide(&mut self, x: Value, signed: bool) -> Value {
        if self.b.func.dfg.value_type(x) == I64 {
            x
        } else if signed {
            self.b.ins().sextend(I64, x)
        } else {
            self.b.ins().uextend(I64, x)
        }
    }
    fn fit(&mut self, x: Value, t: Type) -> Value {
        let f = self.b.func.dfg.value_type(x);
        if f == t {
            x
        } else if f.bits() > t.bits() {
            self.b.ins().ireduce(t, x)
        } else {
            self.b.ins().uextend(t, x)
        }
    }
    /// Result and overflow; `None`: left to the interpreter.
    fn arith(&mut self, op: Bin, t: Num, u: Num, a: &Val, b: &Val, checked: bool) -> Option<(Value, Option<Value>)> {
        use Bin::*;
        let ty = int(t.size as usize)?;
        int(u.size as usize)?;
        if t.kind == Kind::Fat
            || t.kind == Kind::F && matches!(op, Rem | And | Or | Xor | Shl | Shr)
            || checked && (matches!(op, Div | Rem) || t.kind == Kind::F)
        {
            return None;
        }
        if t.kind == Kind::F {
            let (x, y) = (self.operand(a, t.size as u32), self.operand(b, u.size as u32));
            let cc = match op {
                Eq => FloatCC::Equal,
                Ne => FloatCC::NotEqual,
                Lt => FloatCC::LessThan,
                Le => FloatCC::LessThanOrEqual,
                Gt => FloatCC::GreaterThan,
                Ge => FloatCC::GreaterThanOrEqual,
                _ => {
                    let r = match op {
                        Add => self.b.ins().fadd(x, y),
                        Sub => self.b.ins().fsub(x, y),
                        Mul => self.b.ins().fmul(x, y),
                        _ => self.b.ins().fdiv(x, y),
                    };
                    return Some((self.bits(r), None));
                }
            };
            return Some((self.b.ins().fcmp(cc, x, y), None));
        }
        let (x, y) = (self.val(a, t.size as u32), self.val(b, u.size as u32));
        let signed = t.kind == Kind::I;
        let cc = match (op, signed) {
            (Eq, _) => IntCC::Equal,
            (Ne, _) => IntCC::NotEqual,
            (Lt, true) => IntCC::SignedLessThan,
            (Le, true) => IntCC::SignedLessThanOrEqual,
            (Gt, true) => IntCC::SignedGreaterThan,
            (Ge, true) => IntCC::SignedGreaterThanOrEqual,
            (Lt, _) => IntCC::UnsignedLessThan,
            (Le, _) => IntCC::UnsignedLessThanOrEqual,
            (Gt, _) => IntCC::UnsignedGreaterThan,
            (Ge, _) => IntCC::UnsignedGreaterThanOrEqual,
            (Shl | Shr, _) => {
                let bits = ty.bits() as i64;
                // A negative shift overflows too: compared as unsigned, it is huge.
                let n = self.wide(y, false);
                let mask = self.c(bits - 1);
                let by = self.b.ins().band(n, mask);
                let r = match (op, signed) {
                    (Shl, _) => self.b.ins().ishl(x, by),
                    (_, true) => self.b.ins().sshr(x, by),
                    _ => self.b.ins().ushr(x, by),
                };
                let max = self.c(bits);
                return Some((r, checked.then(|| self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, n, max))));
            }
            (And, _) => return Some((self.b.ins().band(x, y), checked.then(|| self.k(I8, 0)))),
            (Or, _) => return Some((self.b.ins().bor(x, y), checked.then(|| self.k(I8, 0)))),
            (Xor, _) => return Some((self.b.ins().bxor(x, y), checked.then(|| self.k(I8, 0)))),
            (Div | Rem, _) => {
                // The interpreter returns 0 rather than faulting; the program has already checked the divisor.
                let (x, y) = (self.wide(x, signed), self.wide(y, signed));
                let r = match (op, signed) {
                    (Div, true) => self.b.ins().sdiv(x, y),
                    (Div, _) => self.b.ins().udiv(x, y),
                    (_, true) => self.b.ins().srem(x, y),
                    _ => self.b.ins().urem(x, y),
                };
                return Some((self.fit(r, ty), None));
            }
            (Add | Sub | Mul, _) => {
                if !checked {
                    return Some((
                        match op {
                            Add => self.b.ins().iadd(x, y),
                            Sub => self.b.ins().isub(x, y),
                            _ => self.b.ins().imul(x, y),
                        },
                        None,
                    ));
                }
                if ty == I64 {
                    let (r, o) = match (op, signed) {
                        (Add, true) => self.b.ins().sadd_overflow(x, y),
                        (Add, _) => self.b.ins().uadd_overflow(x, y),
                        (Sub, true) => self.b.ins().ssub_overflow(x, y),
                        (Sub, _) => self.b.ins().usub_overflow(x, y),
                        (_, true) => self.b.ins().smul_overflow(x, y),
                        _ => self.b.ins().umul_overflow(x, y),
                    };
                    return Some((r, Some(o)));
                }
                let (x, y) = (self.wide(x, signed), self.wide(y, signed));
                let full = match op {
                    Add => self.b.ins().iadd(x, y),
                    Sub => self.b.ins().isub(x, y),
                    _ => self.b.ins().imul(x, y),
                };
                let r = self.b.ins().ireduce(ty, full);
                let back = self.wide(r, signed);
                return Some((r, Some(self.b.ins().icmp(IntCC::NotEqual, back, full))));
            }
        };
        Some((self.b.ins().icmp(cc, x, y), None))
    }
    fn convert(&mut self, from: Num, to: Num, a: &Val) -> Option<Value> {
        let t = int(to.size as usize)?;
        // Only the address of a wide pointer survives the conversion.
        if from.size == 16 && from.kind != Kind::F && to.kind != Kind::F {
            return Some({
                let x = self.val(a, 8);
                self.fit(x, t)
            });
        }
        int(from.size as usize)?;
        let x = self.val(a, from.size as u32);
        Some(match (from.kind, to.kind) {
            (Kind::F, Kind::F) => {
                let f = self.float(x);
                let r = match (from.size, to.size) {
                    (4, 8) => self.b.ins().fpromote(F64, f),
                    (8, 4) => self.b.ins().fdemote(F32, f),
                    _ => return Some(x),
                };
                self.bits(r)
            }
            (Kind::F, k) => {
                let f = self.float(x);
                let big = if to.size == 8 { I64 } else { I32 };
                let signed = k == Kind::I;
                let r =
                    if signed { self.b.ins().fcvt_to_sint_sat(big, f) } else { self.b.ins().fcvt_to_uint_sat(big, f) };
                if big == t {
                    return Some(r);
                }
                let r = if signed {
                    let (lo, hi) = (
                        self.b.ins().iconst(I32, -(1i64 << (t.bits() - 1)) & 0xffff_ffff),
                        self.b.ins().iconst(I32, (1i64 << (t.bits() - 1)) - 1),
                    );
                    let r = self.b.ins().smax(r, lo);
                    self.b.ins().smin(r, hi)
                } else {
                    let hi = self.b.ins().iconst(I32, (1i64 << t.bits()) - 1);
                    self.b.ins().umin(r, hi)
                };
                self.b.ins().ireduce(t, r)
            }
            (k, Kind::F) => {
                let ft = if to.size == 4 { F32 } else { F64 };
                let w = self.wide(x, k == Kind::I);
                let r =
                    if k == Kind::I { self.b.ins().fcvt_from_sint(ft, w) } else { self.b.ins().fcvt_from_uint(ft, w) };
                self.bits(r)
            }
            (Kind::I, _) if from.size < to.size => self.b.ins().sextend(t, x),
            _ => self.fit(x, t),
        })
    }
    fn variant(&mut self, p: &Lp, tag: &Tag, discr: &Option<Box<[u128]>>, size: u8) -> Option<Value> {
        let out = int(size as usize)?;
        let name = |v: u32| discr.as_ref().map_or(v as u128, |d| d[v as usize]);
        if let Enc::Single(v) = tag.enc {
            return Some(self.k(out, name(v)));
        }
        let t = int(tag.size as usize)?;
        match &tag.enc {
            Enc::Single(_) => unreachable!(),
            Enc::Direct(d) => {
                let same = d.iter().enumerate().all(|(i, x)| {
                    trunc(name(i as u32), tag.size) == *x
                        && trunc(name(i as u32), size) == name(i as u32)
                        && (size <= tag.size || name(i as u32) == *x)
                });
                if !same && d.len() > 12 {
                    return None;
                }
                let x = self.read(p, tag.off, tag.size as u32);
                if same {
                    return Some(self.fit(x, out));
                }
                let mut r = self.k(out, name(0));
                for (i, v) in d.iter().enumerate().skip(1) {
                    let (v, n) = (self.k(t, *v), self.k(out, name(i as u32)));
                    let hit = self.b.ins().icmp(IntCC::Equal, x, v);
                    r = self.b.ins().select(hit, n, r);
                }
                Some(r)
            }
            Enc::Niche { untagged, first, last, start } => {
                let linear = (*first..=*last).all(|v| name(v) == name(*first).wrapping_add((v - first) as u128));
                if !linear {
                    return None;
                }
                let x = self.read(p, tag.off, tag.size as u32);
                let s = self.k(t, *start);
                let r = self.b.ins().isub(x, s);
                let max = self.k(t, (last - first) as u128);
                let hit = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, r, max);
                let (r, f) = (self.fit(r, out), self.k(out, name(*first)));
                let (r, other) = (self.b.ins().iadd(r, f), self.k(out, name(*untagged)));
                Some(self.b.ins().select(hit, r, other))
            }
        }
    }
    /// Translates a simple instruction; false if it must go through a helper function.
    fn simple(&mut self, op: &Op<'db>) -> bool {
        match op {
            Op::Copy { d, s, n } => self.copy(d, s, *n),
            Op::Addr { d, p, fat } => {
                let (a, m) = self.addr(p);
                if !*fat {
                    self.write(d, 8, a);
                } else if d.steps.is_empty() {
                    self.set(d.base, 8, a);
                    self.set(d.base + 8, 8, m);
                } else {
                    let to = self.addr(d).0;
                    self.b.ins().store(MEM, a, to, 0);
                    self.b.ins().store(MEM, m, to, 8);
                }
            }
            Op::Bin { op, t, u, d, a, b } => {
                let Some((r, _)) = self.arith(*op, *t, *u, a, b, false) else { return false };
                self.write(d, if op.is_cmp() { 1 } else { t.size as u32 }, r);
            }
            Op::Checked { op, t, u, d, f, a, b } => {
                let Some((r, Some(o))) = self.arith(*op, *t, *u, a, b, true) else { return false };
                self.write(d, t.size as u32, r);
                self.write(f, 1, o);
            }
            Op::Un { op, t, d, a } => {
                let n = t.size.max(1);
                if int(n as usize).is_none() {
                    return false;
                }
                let x = self.val(a, n as u32);
                let r = match (op, t.kind, t.size) {
                    (_, _, 0) => {
                        let one = self.k(I8, 1);
                        self.b.ins().bxor(x, one)
                    }
                    (Un::Not, ..) => self.b.ins().bnot(x),
                    (Un::Neg, Kind::F, n) => {
                        let s = self.k(int(n as usize).unwrap(), 1 << (n as u32 * 8 - 1));
                        self.b.ins().bxor(x, s)
                    }
                    (Un::Neg, ..) => self.b.ins().ineg(x),
                };
                self.write(d, n as u32, r);
            }
            Op::Conv { from, to, d, a } => {
                let Some(r) = self.convert(*from, *to, a) else { return false };
                self.write(d, to.size as u32, r);
            }
            Op::BytesEq { d, a, b, len } => {
                let pair = |g: &mut Self, v: &Val| -> (Value, Value) {
                    let x = g.val(v, 8);
                    let n = match (len, v) {
                        (Some(l), _) => g.c(*l as i64),
                        (_, Val::C(c)) => g.c((c.get() >> 64) as i64),
                        (_, Val::P(p)) => g.read(&at(p, 8), 0, 8),
                        (_, Val::M(p)) => g.val(&Val::M(p.wrapping_add(8)), 8),
                    };
                    (x, n)
                };
                let ((x, nx), (y, ny)) = (pair(self, a), pair(self, b));
                let r = self.call(same as *const () as usize, &[x, nx, y, ny], Some(I8)).unwrap();
                self.write(d, 1, r);
            }
            // A whole register, written at once.
            Op::Repeat { d, s, n: n @ (1 | 2 | 4), count } if matches!(n * count, 2 | 4 | 8) => {
                let v = self.val(s, *n as u32);
                let v = self.wide(v, false);
                let ones = self.c((0..*count).map(|i| 1 << (i * n * 8)).sum());
                let v = self.b.ins().imul(v, ones);
                let v = self.fit(v, int(n * count).unwrap());
                self.write(d, (n * count) as u32, v);
            }
            Op::Repeat { d, s, n, count } if int(*n).is_some() && *count <= 16 && d.steps.is_empty() => {
                let v = self.val(s, *n as u32);
                for i in 0..*count {
                    self.set(d.base + (i * n) as u32, *n as u32, v);
                }
            }
            Op::Repeat { d, s, n: 1, count } => {
                let v = self.val(s, 1);
                let v = self.wide(v, false);
                self.splat(d, v, *count);
            }
            Op::Repeat { d, s: Val::C(c), n: n @ (2 | 4 | 8 | 16), count }
                if c.get().to_le_bytes()[..*n].iter().all(|b| *b == c.get() as u8) =>
            {
                let v = self.c(c.get() as u8 as i64);
                self.splat(d, v, n * count);
            }
            Op::Variant { d, p, tag, discr, size } => {
                let Some(v) = self.variant(p, tag, discr, *size) else { return false };
                self.write(d, *size as u32, v);
            }
            Op::Load { d, p, n } => {
                let a = self.val(p, 8);
                let v = self.b.ins().atomic_load(int(*n as usize).unwrap(), MemFlagsData::new(), a);
                self.write(d, *n as u32, v);
            }
            Op::Store { p, s, n } => {
                let a = self.val(p, 8);
                let v = self.val(s, *n as u32);
                self.b.ins().atomic_store(MemFlagsData::new(), v, a);
            }
            Op::Len { d, p, fixed } => {
                let n = match fixed {
                    Some(n) => self.c(*n as i64),
                    None => self.addr(p).1,
                };
                self.write(d, 8, n);
            }
            _ => return false,
        }
        true
    }
    /// Writes the byte `v` (0 to 255, on 64 bits) `n` times.
    fn splat(&mut self, d: &Lp, v: Value, n: usize) {
        if n == 0 {
            return;
        }
        let slot = d.steps.is_empty().then_some(d.base);
        let a = self.addr(d).0;
        if let Some(b) = slot {
            self.flush(b, n as u32);
        }
        if n > 64 {
            let n = self.c(n as i64);
            self.call(fill as *const () as usize, &[a, v, n], None);
        } else {
            let ones = self.c(0x0101_0101_0101_0101);
            let v = self.b.ins().imul(v, ones);
            for (o, k) in self.pieces(None, n as u32) {
                let v = self.fit(v, int(k as usize).unwrap());
                self.b.ins().store(MEM, v, a, o as i32);
            }
        }
        if let Some(b) = slot {
            self.reload(b, n as u32);
        }
    }
    /// Copy of `count` elements of `n` bytes between two addresses, which may overlap.
    fn copy_many(&mut self, args: &[Val], n: usize) {
        if n == 0 {
            return;
        }
        let (s, d) = (self.val(&args[0], 8), self.val(&args[1], 8));
        if let Val::C(c) = &args[2]
            && let (size, Some(n)) = (n, (c.get() as usize).checked_mul(n))
            && n <= 64
        {
            // Sixteen small elements: a vector, read whole by what follows. Two words are rather a wide pointer.
            let parts = if n == 16 && size < 8 { vec![(0, 16)] } else { self.pieces(None, n as u32) };
            // Everything is read before writing.
            let vals: Vec<Value> =
                parts.iter().map(|(o, k)| self.b.ins().load(reg(*k as usize).unwrap(), MEM, s, *o as i32)).collect();
            for ((o, _), v) in parts.into_iter().zip(vals) {
                self.b.ins().store(MEM, v, d, o as i32);
            }
            return;
        }
        let c = self.val(&args[2], 8);
        let len = self.muli(c, n);
        self.call(copy as *const () as usize, &[d, s, len], None);
    }
    fn select(&mut self, args: &[Val], n: usize, d: &Lp) {
        let k = n.min(8) as u32;
        let c = self.val(&args[0], 1);
        let half = |v: &Val, o: usize| match v {
            Val::C(c) => Val::c(c.get() >> (o * 8)),
            Val::M(p) => Val::M(p.wrapping_add(o)),
            Val::P(p) => Val::P(at(p, o)),
        };
        let vals: Vec<(usize, Value)> = (0..n)
            .step_by(8)
            .map(|o| {
                let (x, y) = (self.val(&half(&args[1], o), k), self.val(&half(&args[2], o), k));
                (o, self.b.ins().select(c, x, y))
            })
            .collect();
        // The address is computed only once: it may depend on what is written.
        if d.steps.is_empty() {
            for (o, v) in vals {
                self.set(d.base + o as u32, k, v);
            }
        } else {
            let a = self.addr(d).0;
            for (o, v) in vals {
                self.b.ins().store(MEM, v, a, o as i32);
            }
        }
    }
    /// Goes through a helper function, which reads and writes the frame.
    fn helped(&mut self, op: &Op<'db>, f: usize, ret: Option<Type>) -> Option<Value> {
        let op: &mut Op<'db> = Box::leak(Box::new(op.clone()));
        let ptr = op as *mut Op<'db> as i64;
        let (mut reads, mut writes) = (vec![], vec![]);
        for a in accesses(op) {
            if let Some(p) = lp_of(&a) {
                reads.extend(base_reads(p));
            }
            match &a {
                A::Read(Val::P(p), n) if p.steps.is_empty() => reads.push((p.base, *n as u32)),
                A::ReadAt(p, o, n) if p.steps.is_empty() => reads.push((p.base + *o as u32, *n as u32)),
                A::Write(p, n) if p.steps.is_empty() => {
                    reads.push((p.base, *n as u32));
                    writes.push((p.base, *n as u32));
                }
                _ => {}
            }
        }
        for (at, n) in reads {
            self.flush(at, n);
        }
        let (p, b) = (self.c(ptr), self.base);
        let r = self.call(f, &[p, b], ret);
        for (at, n) in writes {
            self.reload(at, n);
        }
        r
    }
    /// Copy to an address, or from an address, outside the current frame.
    fn copy_out(&mut self, d: Value, off: u32, s: &Val, n: usize) {
        let n = if let Val::C(_) = s { n.min(16) } else { n };
        if n == 0 {
            return;
        }
        if n > 64 {
            let src = match s {
                Val::P(p) => {
                    if p.steps.is_empty() {
                        self.flush(p.base, n as u32);
                    }
                    self.addr(p).0
                }
                Val::M(p) => self.c(*p as i64),
                Val::C(_) => unreachable!(),
            };
            let (dst, len) = (self.addi(d, off as usize), self.c(n as i64));
            self.call(copy as *const () as usize, &[dst, src, len], None);
            return;
        }
        let slot = if let Val::P(p) = s { p.steps.is_empty().then_some(p.base) } else { None };
        let src = match s {
            Val::P(p) if slot.is_none() => Some(self.addr(p).0),
            Val::M(p) => Some(self.c(*p as i64)),
            _ => None,
        };
        for (o, k) in self.pieces(slot, n as u32) {
            let t = reg(k as usize).unwrap();
            let v = match (s, src) {
                (Val::C(c), _) => self.k(t, c.get() >> (o * 8)),
                (_, Some(a)) => self.b.ins().load(t, MEM, a, o as i32),
                _ => self.get(slot.unwrap() + o, k),
            };
            self.b.ins().store(MEM, v, d, (off + o) as i32);
        }
    }
    fn copy_in(&mut self, d: Result<u32, Value>, s: Value, n: usize) {
        if n == 0 {
            return;
        }
        if n > 64 {
            let (dst, len) = (
                match d {
                    Ok(at) => {
                        self.flush(at, n as u32);
                        let b = self.base;
                        self.addi(b, at as usize)
                    }
                    Err(a) => a,
                },
                self.c(n as i64),
            );
            self.call(copy as *const () as usize, &[dst, s, len], None);
            if let Ok(at) = d {
                self.reload(at, n as u32);
            }
            return;
        }
        for (o, k) in self.pieces(d.ok(), n as u32) {
            let v = self.b.ins().load(reg(k as usize).unwrap(), MEM, s, o as i32);
            match d {
                Ok(at) => self.set(at + o, k, v),
                Err(a) => {
                    self.b.ins().store(MEM, v, a, o as i32);
                }
            }
        }
    }
    /// Split of `n` bytes aligned with the variables of the register at `at`.
    fn pieces(&self, at: Option<u32>, n: u32) -> Vec<(u32, u32)> {
        let (mut v, mut o) = (vec![], 0);
        while o < n {
            let rest = n - o;
            let k = at.and_then(|b| self.vars.get(&(b + o))).map(|v| v.0).filter(|k| *k <= rest).unwrap_or_else(|| {
                let next = at
                    .and_then(|b| self.vars.range(b + o + 1..b + n).next().map(|v| *v.0 - b - o))
                    .unwrap_or(rest)
                    .min(rest)
                    .min(8);
                1 << next.ilog2()
            });
            v.push((o, k));
            o += k;
        }
        v
    }
    /// Continues if `x` is zero, otherwise goes to `slow`.
    fn unless(&mut self, x: Value, slow: ir::Block) {
        let go = self.b.create_block();
        self.b.ins().brif(x, slow, &[], go, &[]);
        self.b.switch_to_block(go);
    }
    /// Direct call of a compiled function. `slow`: leave everything to the interpreter, `pc` being the call.
    fn direct(
        &mut self,
        who: Who<'db>,
        args: &[(u32, usize)],
        ret: usize,
        fill: &dyn Fn(&mut Self, Value),
        d: Option<&Lp>,
        next: ir::Block,
        live: &[u32],
        pc: usize,
        slow: ir::Block,
    ) {
        use std::mem::offset_of;
        let e = match who {
            Who::Known(e) => self.c(e as *const Entry<'db> as i64),
            Who::Read(e) => e,
        };
        let code = self.b.ins().load(I64, MEM, e, offset_of!(Entry<'db>, code) as i32);
        let none = self.b.ins().icmp_imm_u(IntCC::Equal, code, 0);
        self.unless(none, slow);
        let f = self.b.ins().load(I64, MEM, code, offset_of!(Code<'db>, addr) as i32);
        let none = self.b.ins().icmp_imm_u(IntCC::Equal, f, 0);
        self.unless(none, slow);
        if let Who::Read(_) = who {
            let s = self.b.ins().load(I64, MEM, e, offset_of!(Entry<'db>, digest) as i32);
            let want = self.c(shape(args, ret) as i64);
            let other = self.b.ins().icmp(IntCC::NotEqual, s, want);
            self.unless(other, slow);
        }
        // Place of the new frame, and everything that needs the interpreter first.
        let t = self.ctx;
        let sp = self.b.ins().load(I64, MEM, t, offset_of!(Thread, stacks.sp) as i32);
        let up = self.addi(sp, 15);
        let at = self.b.ins().band_imm_s(up, -16);
        let size = self.b.ins().load(I64, MEM, code, offset_of!(Code<'db>, frame) as i32);
        let end = self.b.ins().iadd(at, size);
        let max = self.b.ins().load(I64, MEM, t, offset_of!(Thread, stacks.end) as i32);
        let full = self.b.ins().icmp(IntCC::UnsignedGreaterThan, end, max);
        let low = self.b.ins().load(I64, MEM, t, offset_of!(Thread, stacks.low) as i32);
        let host = self.b.ins().get_stack_pointer(I64);
        let deep = self.b.ins().icmp(IntCC::UnsignedLessThan, host, low);
        let a = self.c(self.waiting as i64);
        let w = self.b.ins().load(I64, MEM, a, 0);
        let w = self.b.ins().icmp_imm_u(IntCC::NotEqual, w, 0);
        let x = self.b.ins().bor(full, deep);
        let x = self.b.ins().bor(x, w);
        self.unless(x, slow);
        // The result goes to an address computed before the call.
        let out = d.filter(|d| !d.steps.is_empty()).map(|d| self.addr(d).0);
        fill(self, at);
        self.b.ins().store(MEM, end, t, offset_of!(Thread, stacks.sp) as i32);
        let mut s = ir::Signature::new(CallConv::SystemV);
        s.params.extend([AbiParam::new(I64), AbiParam::new(I32), AbiParam::new(I64)]);
        s.returns.push(AbiParam::new(I32));
        let s = self.b.import_signature(s);
        let zero = self.b.ins().iconst(I32, 0);
        let i = self.b.ins().call_indirect(s, f, &[at, zero, t]);
        let r = self.b.inst_results(i)[0];
        let (done, held) = (self.b.create_block(), self.b.create_block());
        let ok = self.b.ins().icmp_imm_u(IntCC::Equal, r, DONE as i64);
        self.b.ins().brif(ok, done, &[], held, &[]);
        self.b.set_cold_block(held);
        self.b.switch_to_block(held);
        let to = match (out, d) {
            (Some(a), _) => a,
            (None, Some(d)) => {
                let b = self.base;
                self.addi(b, d.base as usize)
            }
            _ => self.base,
        };
        self.call(suspend as *const () as usize, &[t, code, r, at, sp, to], None);
        self.leave(live, pc);
        self.b.switch_to_block(done);
        self.b.ins().store(MEM, sp, t, offset_of!(Thread, stacks.sp) as i32);
        if let Some(d) = d {
            self.copy_in(out.map_or(Ok(d.base), Err), at, ret);
        }
        self.b.ins().jump(next, &[]);
    }
    /// Writes the arguments of a call in the new frame; the missing ones are zero.
    fn pass(&mut self, vals: &[Val], args: &[(u32, usize)], at: Value) {
        for (v, (o, n)) in vals.iter().zip(args) {
            self.copy_out(at, *o, v, *n);
        }
        for (o, _) in args.iter().skip(vals.len()) {
            let z = self.c(0);
            self.b.ins().store(MEM, z, at, *o as i32);
        }
    }
    /// Function of the machine behind a code pointer; `slow` if it is native code.
    fn decode(&mut self, p: Value, slow: ir::Block) -> Value {
        let [base, size, half, entry] = crate::runtime::ffi::decoder();
        let b = self.c(base as i64);
        let o = self.b.ins().isub(p, b);
        let z = self.c(size as i64);
        let native = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, o, z);
        self.unless(native, slow);
        let c = self.b.ins().load(I64, MEM, p, half as i32);
        self.b.ins().load(I64, MEM, c, entry as i32)
    }
    /// Tries a direct call; the current block is always terminated, at worst by a jump to `slow`.
    fn try_direct(&mut self, op: &Op<'db>, live: &[u32], pc: usize, slow: ir::Block) {
        match op {
            Op::Call { e, args, d, ret, next: n, .. }
                if let Some(c) = e.code.get()
                    && c.ret == *ret
                    && e.shape.get().is_none_or(|s| s == c.shape()) =>
            {
                // This shape is from now on the only one this function can publish.
                e.fix(c);
                self.direct(
                    Who::Known(e),
                    &c.args,
                    *ret,
                    &|g, at| g.pass(args, &c.args, at),
                    Some(d),
                    self.blocks[*n as usize],
                    live,
                    pc,
                    slow,
                );
            }
            Op::CallPtr { f, args, d, ret, next: n, seen, .. }
                if let Some(c) = seen.get().and_then(|e| e.code.get())
                    && c.ret == *ret =>
            {
                let p = self.val(f, 8);
                let e = self.decode(p, slow);
                self.direct(
                    Who::Read(e),
                    &c.args,
                    *ret,
                    &|g, at| g.pass(args, &c.args, at),
                    Some(d),
                    self.blocks[*n as usize],
                    live,
                    pc,
                    slow,
                );
            }
            Op::CallDyn(y) => {
                let known: Vec<_> = y
                    .seen
                    .iter()
                    .filter_map(|(vt, e)| {
                        e.code
                            .get()
                            .filter(|c| c.ret == y.ret && e.shape.get().is_none_or(|s| s == c.shape()))
                            .map(|c| (vt, e, c))
                    })
                    .take(4)
                    .collect();
                if known.is_empty() {
                    self.b.ins().jump(slow, &[]);
                    return;
                }
                let a = self.c(self.epoch as i64);
                let now = self.b.ins().load(I64, MEM, a, 0);
                let was = self.c(unsafe { *(self.epoch as *const u64) } as i64);
                let old = self.b.ins().icmp(IntCC::NotEqual, now, was);
                self.unless(old, slow);
                let vt = match (&y.args[0], y.by_value) {
                    (Val::P(p), true) => self.addr(p).1,
                    (Val::P(p), false) => self.read(p, 8, 8),
                    (Val::C(c), _) => self.c((c.get() >> 64) as i64),
                    (Val::M(p), _) => self.val(&Val::M(p.wrapping_add(8)), 8),
                };
                for (v, e, c) in known {
                    let v = self.c(v as i64);
                    let hit = self.b.ins().icmp(IntCC::Equal, vt, v);
                    let (yes, no) = (self.b.create_block(), self.b.create_block());
                    self.b.ins().brif(hit, yes, &[], no, &[]);
                    self.b.switch_to_block(yes);
                    e.fix(c);
                    self.direct(
                        Who::Known(e),
                        &c.args,
                        y.ret,
                        &|g, at| g.pass(&y.args, &c.args, at),
                        Some(&y.d),
                        self.blocks[y.next as usize],
                        live,
                        pc,
                        slow,
                    );
                    self.b.switch_to_block(no);
                }
                self.b.ins().jump(slow, &[]);
            }
            Op::DropAt { e, p, next: n, .. } => {
                let c = match e {
                    Some(e) => {
                        let Some(c) = e.code.get().filter(|c| {
                            c.args.len() == 1 && c.ret == 0 && e.shape.get().is_none_or(|s| s == c.shape())
                        }) else {
                            self.b.ins().jump(slow, &[]);
                            return;
                        };
                        e.fix(c);
                        Some(c.args.clone())
                    }
                    None => None,
                };
                let (a, m) = self.addr(p);
                let who = match e {
                    Some(e) => Who::Known(e),
                    None => {
                        let f = self.b.ins().load(I64, MEM, m, 0);
                        let (some, n) = (self.b.create_block(), self.blocks[*n as usize]);
                        self.b.ins().brif(f, some, &[], n, &[]);
                        self.b.switch_to_block(some);
                        Who::Read(self.decode(f, slow))
                    }
                };
                let args = c.unwrap_or_else(|| vec![(0, 8)]);
                let (o, wide) = (args[0].0 as i32, args[0].1 == 16);
                self.direct(
                    who,
                    &args,
                    0,
                    &|g, at| {
                        g.b.ins().store(MEM, a, at, o);
                        if wide {
                            g.b.ins().store(MEM, m, at, o + 8);
                        }
                    },
                    None,
                    self.blocks[*n as usize],
                    live,
                    pc,
                    slow,
                );
            }
            _ => {
                self.b.ins().jump(slow, &[]);
            }
        }
    }
    /// Hands over to the interpreter, which will run the instruction `pc`.
    fn leave(&mut self, live: &[u32], pc: usize) {
        for at in live {
            self.spill(*at);
        }
        let pc = self.b.ins().iconst(I32, pc as i64);
        self.b.ins().return_(&[pc]);
    }
}

impl<'db> Ir<'db> {
    /// Registers worth a variable: for each one, the most used split.
    fn slots(&mut self, tr: &crate::codegen::opt::Tracked) -> Vec<(u32, u32)> {
        let vectors = self.vectors();
        let mut uses: BTreeMap<(u32, u32), usize> = BTreeMap::new();
        for b in &mut self.blocks {
            for op in b {
                let wide = matches!(op, Op::Copy { n, .. } if *n > 8);
                for a in accesses(op) {
                    let mut hit = |at: u32, n: u32, w: usize| {
                        if matches!(n, 1 | 2 | 4 | 8) || n == 16 && vectors.contains(&at) {
                            *uses.entry((at, n)).or_default() += w;
                        } else if wide && n % 8 == 0 && n <= 64 {
                            for i in 0..n / 8 {
                                *uses.entry((at + i * 8, 8)).or_default() += 1;
                            }
                        }
                    };
                    if let Some(p) = lp_of(&a) {
                        for (at, n) in base_reads(p) {
                            if n == 16 {
                                hit(at, 8, 2);
                                hit(at + 8, 8, 2);
                            } else {
                                hit(at, n, 2);
                            }
                        }
                    }
                    match &a {
                        A::Read(Val::P(p), n) if p.steps.is_empty() => hit(p.base, *n as u32, 2),
                        A::Write(p, n) if p.steps.is_empty() => hit(p.base, *n as u32, 2),
                        A::ReadAt(p, o, n) if p.steps.is_empty() => hit(p.base + *o as u32, *n as u32, 2),
                        _ => {}
                    }
                }
            }
        }
        let mut v: Vec<_> = uses
            .into_iter()
            .filter(|((at, n), _)| self.is_tracked(tr, *at) && self.local(*at).is_some_and(|l| at + n <= l.1))
            .collect();
        v.sort_by_key(|(k, n)| (std::cmp::Reverse(*n), *k));
        let mut out: BTreeMap<u32, u32> = BTreeMap::new();
        for ((at, n), _) in v {
            if !out.range(at.saturating_sub(16)..at + n).any(|(o, m)| o + m > at) {
                out.insert(at, n);
            }
        }
        out.into_iter().collect()
    }
}

/// Translation of the blocks.
impl<'db> Gen<'_, 'db> {
    /// Variables useful to what follows, among the registers alive `l`.
    fn alive(&self, l: &[u64]) -> Vec<u32> {
        self.vars.iter().filter(|(at, (n, _))| self.ir.any_live(&self.tr, l, **at, *n)).map(|(at, _)| *at).collect()
    }
    /// Instruction by which the interpreter enters the block `b`.
    fn enter(&mut self, b: u32) -> u32 {
        if let Some(pc) = self.doors.get(&b) {
            return *pc as u32;
        }
        let l = self.alive(&self.live[b as usize]);
        let pc = self.ops.len();
        self.resume(self.blocks[b as usize], l);
        self.doors.insert(b, pc);
        pc as u32
    }
    /// Next instruction for the interpreter: come back to `to`.
    fn resume(&mut self, to: ir::Block, live: Vec<u32>) {
        self.ops.push(Op::Jit { f: 0, entry: self.entries.len() as u32 });
        self.entries.push((to, live));
    }
    /// Lets a waiting thread through, then continues.
    fn pause(&mut self, live: Vec<u32>) {
        let (go, stop) = (self.b.create_block(), self.b.create_block());
        let a = self.c(self.waiting as i64);
        let w = self.b.ins().load(I64, MEM, a, 0);
        self.b.ins().brif(w, stop, &[], go, &[]);
        self.b.set_cold_block(stop);
        self.b.switch_to_block(stop);
        self.leave(&live, self.ops.len());
        self.ops.push(Op::Yield);
        self.resume(go, live);
        self.b.switch_to_block(go);
    }
    /// Translates a block. `back`: whether a jump to this block goes backward. `None`: this function cannot be compiled.
    fn block(&mut self, mut src: Vec<Op<'db>>, ret: usize, back: &dyn Fn(u32) -> bool) -> Option<()> {
        // Alive before each instruction, and after the last one.
        let mut before = vec![vec![]; src.len() + 1];
        let mut l = vec![0u64; self.tr.words];
        for k in (0..src.len()).rev() {
            before[k + 1] = l.clone();
            self.ir.back(&mut src[k], &mut l, &self.live, &self.tr, ret);
        }
        before[0] = l;
        for (op, before) in src.iter().zip(&before) {
            self.op(op, before, back)?;
        }
        Some(())
    }
    /// `before`: registers alive before the instruction.
    fn op(&mut self, op: &Op<'db>, before: &[u64], back: &dyn Fn(u32) -> bool) -> Option<()> {
        match op {
            Op::Jump(_) | Op::Switch { .. } => {
                // The jump itself is replayed after the pause: its operands are still alive.
                if goes(op, back) {
                    let l = self.alive(before);
                    self.pause(l);
                }
                self.jump(op)?;
            }
            Op::Assert { a, expected, fail } => {
                let x = self.val(a, 1);
                let ok = self.b.create_block();
                let bad = self.blocks[*fail as usize];
                if *expected {
                    self.b.ins().brif(x, ok, &[], bad, &[]);
                } else {
                    self.b.ins().brif(x, bad, &[], ok, &[]);
                }
                self.b.switch_to_block(ok);
            }
            Op::Native { direct: Some(Direct::Nop), .. } => {}
            Op::Native { direct: Some(Direct::Call(f, ret)), args, sizes, d, .. } if sizes.iter().all(|n| *n == 8) => {
                let args: Vec<Value> = args.iter().map(|a| self.val(a, 8)).collect();
                if let Some(r) = self.call(*f, &args, ret.then_some(I64)) {
                    self.write(d, 8, r);
                }
            }
            Op::Native { direct: Some(Direct::Copy(n)), args, .. } => self.copy_many(args, *n),
            Op::Native { direct: Some(Direct::Select(n)), args, d, .. } => self.select(args, *n, d),
            Op::Native { direct: Some(Direct::Simd(s, t)), args, sizes, d, ret, .. }
                if self.simd(*s, *t, args, sizes, d, *ret) => {}
            Op::Native { direct: Some(direct), args, sizes, d, ret, .. }
                if self.number(*direct, args, sizes, d, *ret) => {}
            Op::Native { .. } => self.native(op),
            Op::Return => {
                for at in self.alive(before) {
                    self.spill(at);
                }
                let r = self.b.ins().iconst(I32, DONE as i64);
                self.b.ins().return_(&[r]);
            }
            op if is_end(op) => self.call_op(op, before),
            Op::Yield => {
                let l = self.alive(before);
                self.pause(l);
            }
            op => {
                if !self.simple(op) {
                    self.helped(op, pure_op as *const () as usize, None);
                }
            }
        }
        Some(())
    }
    fn jump(&mut self, op: &Op<'db>) -> Option<()> {
        match op {
            Op::Jump(t) => {
                self.b.ins().jump(self.blocks[*t as usize], &[]);
            }
            Op::Switch { a, t, cases, other } if int(t.size as usize).is_some() => {
                let x = self.val(a, t.size as u32);
                let mut s = Switch::new();
                let mut seen = std::collections::HashSet::new();
                for (c, to) in cases {
                    let c = trunc(*c, t.size);
                    if seen.insert(c) {
                        s.set_entry(c, self.blocks[*to as usize]);
                    }
                }
                s.emit(&mut self.b, x, self.blocks[*other as usize]);
            }
            _ => return None,
        }
        Some(())
    }
    /// Native function without a translation of its own.
    fn native(&mut self, op: &Op<'db>) {
        let failed = self.helped(op, native_op as *const () as usize, Some(I8)).unwrap();
        let (ok, bad) = (self.b.create_block(), self.b.create_block());
        self.b.ins().brif(failed, bad, &[], ok, &[]);
        self.b.set_cold_block(bad);
        self.b.switch_to_block(bad);
        let pc = self.ops.len();
        self.ops.push(Op::Failed);
        self.leave(&[], pc);
        self.b.switch_to_block(ok);
    }
    /// Call, or anything else that ends a block: directly if possible, otherwise by the interpreter.
    fn call_op(&mut self, op: &Op<'db>, before: &[u64]) {
        let mut op = op.clone();
        let pc = self.ops.len();
        self.ops.push(Op::Unreachable);
        let l = self.alive(before);
        let slow = self.b.create_block();
        self.try_direct(&op, &l, pc, slow);
        self.b.set_cold_block(slow);
        self.b.switch_to_block(slow);
        self.leave(&l, pc);
        targets(&mut op, |t, _| *t = self.enter(*t));
        self.ops[pc] = op;
    }
    /// Entry dispatch: reads the live variables again, then joins the block. `which`: number of the entry.
    fn dispatch(&mut self, door: ir::Block, which: Value) {
        let mut s = Switch::new();
        let entries = std::mem::take(&mut self.entries);
        let landing: Vec<ir::Block> = entries.iter().map(|_| self.b.create_block()).collect();
        for (i, l) in landing.iter().enumerate() {
            s.set_entry(i as u128, *l);
        }
        let never = self.b.create_block();
        self.b.switch_to_block(door);
        // A direct call always arrives through the first one.
        let (start, others) = (landing[0], self.b.create_block());
        self.b.ins().brif(which, others, &[], start, &[]);
        self.b.switch_to_block(others);
        s.emit(&mut self.b, which, never);
        self.b.switch_to_block(never);
        self.b.ins().trap(ir::TrapCode::unwrap_user(1));
        for ((to, l), here) in entries.into_iter().zip(landing) {
            self.b.switch_to_block(here);
            for at in l {
                self.fill(at);
            }
            self.b.ins().jump(to, &[]);
        }
    }
}
/// Whether an instruction can jump to a block accepted by `to`.
fn goes(op: &Op<'_>, to: &dyn Fn(u32) -> bool) -> bool {
    let mut r = false;
    targets(&mut op.clone(), |t, _| r |= to(*t));
    r
}

/// Prepares the compilation of `old`, already optimized. `waiting`: address of the request to switch threads.
pub fn build<'db>(old: &Code<'db>, waiting: usize, epoch: usize) -> Option<Pending<'db>> {
    let mut ir: Ir<'db> = (**old.opt.as_ref()?).clone();
    if ir.blocks.iter().map(Vec::len).sum::<usize>() > MAX_OPS || old.align > 16 {
        return None;
    }
    let tr = ir.tracked();
    let live = ir.liveness(&tr, old.ret);
    let (_, order) = ir.preds();
    let slots = ir.slots(&tr);
    let mut floats = ir.floats();
    floats.retain(|at| slots.iter().any(|(o, n)| o == at && matches!(n, 4 | 8)));
    let mut rank = vec![usize::MAX; ir.blocks.len()];
    for (i, b) in order.iter().enumerate() {
        rank[*b as usize] = i;
    }

    let mut func = ir::Function::new();
    func.signature = ir::Signature::new(CallConv::SystemV);
    func.signature.params.extend([AbiParam::new(I64), AbiParam::new(I32), AbiParam::new(I64)]);
    func.signature.returns.push(AbiParam::new(I32));
    let mut fcx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fcx);
    let first = b.create_block();
    b.append_block_params_for_function_params(first);
    b.switch_to_block(first);
    let (base, which, ctx) = (b.block_params(first)[0], b.block_params(first)[1], b.block_params(first)[2]);
    let mut vars = BTreeMap::new();
    for (at, n) in slots {
        let v = b.declare_var(if floats.contains(&at) { floats::of(n) } else { reg(n as usize)? });
        vars.insert(at, (n, v));
    }
    let door = b.create_block();
    b.ins().jump(door, &[]);
    let blocks: Vec<ir::Block> = rank.iter().map(|_| b.create_block()).collect();
    let mut code = std::mem::take(&mut ir.blocks);
    let roots = std::mem::take(&mut ir.roots);
    let mut g = Gen {
        b,
        base,
        ops: vec![],
        vars,
        floats,
        entries: vec![],
        waiting,
        epoch,
        ctx,
        ir,
        tr,
        live,
        blocks,
        doors: BTreeMap::new(),
    };
    // A call arrives by the first instruction.
    g.enter(0);
    g.ops.push(Op::Unreachable);

    let mut heads = vec![];
    for (i, &bi) in order.iter().enumerate() {
        let src = std::mem::take(&mut code[bi as usize]);
        for op in &src {
            targets(&mut op.clone(), |t, _| {
                if rank[*t as usize] <= i && !heads.contains(t) {
                    heads.push(*t);
                }
            });
        }
        g.b.switch_to_block(g.blocks[bi as usize]);
        g.block(src, old.ret, &|t| rank[t as usize] <= i)?;
    }
    let osr = roots.into_iter().map(|(pc, b)| (pc, g.enter(b))).collect();
    let heads = heads.into_iter().map(|b| (b, g.enter(b))).collect();
    g.dispatch(door, which);
    // Blocks never reached.
    for (i, r) in rank.iter().enumerate() {
        if *r == usize::MAX {
            g.b.switch_to_block(g.blocks[i]);
            g.b.ins().trap(ir::TrapCode::unwrap_user(1));
        }
    }
    g.b.seal_all_blocks();
    let ops = std::mem::take(&mut g.ops);
    g.b.finalize(isa().frontend_config());
    let code = Code {
        ops,
        frame: old.frame,
        align: old.align,
        args: old.args.clone(),
        ret: old.ret,
        name: old.name.clone(),
        opt: old.opt.clone(),
        osr,
        heads,
        settled: crate::codegen::shared::Shared::new(true),
        inlined: old.inlined.clone(),
        ..Default::default()
    };
    Some(Pending { slot: submit(func), code: RefCell::new(Some(code)) })
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;

    /// Runs a native function in machine code; `None` if it was left to the closure. The constants of four bytes and the
    /// addresses are given as they are, the other arguments through registers.
    pub fn run(direct: Direct, args: &[(Val, u32)], ret: usize) -> Option<u128> {
        let reg = |base| Lp { base, steps: [].into() };
        let mut ops = vec![];
        let mut vals = vec![];
        for (i, (v, n)) in args.iter().enumerate() {
            if *n == 4 || matches!(v, Val::M(_)) {
                vals.push(v.clone());
            } else {
                let r = reg(16 + 16 * i as u32);
                ops.push(Op::Copy { d: r.clone(), s: v.clone(), n: *n as usize });
                vals.push(Val::P(r));
            }
        }
        ops.push(Op::Native {
            f: Rc::new(|_, _| Err("closure".into())),
            args: vals.into(),
            sizes: args.iter().map(|a| a.1).collect(),
            d: reg(0),
            ret,
            direct: Some(direct),
        });
        ops.push(Op::Return);
        let mut frame = [0u128; 4];
        go(ops, (0..4).map(|i| (i * 16, 16)).collect(), ret, &mut frame).then(|| trunc(frame[0], ret as u8))
    }
    /// Compiles and runs these instructions; false if they gave way to the interpreter.
    fn go(ops: Vec<Op<'static>>, locals: Vec<(u32, u32)>, ret: usize, frame: &mut [u128; 4]) -> bool {
        let ir = Ir { blocks: vec![ops], locals, frame: 64, roots: vec![], inlined: vec![], weight: 0 };
        let code = Code { opt: Some(Box::new(ir)), frame: 64, align: 16, ret, ..Default::default() };
        let quiet = 0u64;
        let at = &raw const quiet as usize;
        let done = build(&code, at, at).expect("translated").take(true).expect("compiled");
        let Op::Jit { f, .. } = done.ops[0] else { panic!("entry expected") };
        unsafe {
            let f: extern "C" fn(*mut u8, u32, usize) -> u32 = std::mem::transmute(f);
            f(frame.as_mut_ptr().cast(), 0, 0) == DONE
        }
    }

    /// Reads and writes of all sizes that overlap: the same bytes as in the interpreter.
    #[test]
    fn overlapping_registers() {
        let mut seed = 1u64;
        let mut next = move |n: u32| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as u32 % n
        };
        let reg = |base| Lp { base, steps: [].into() };
        for round in 0..1000 {
            let mut ops: Vec<Op<'static>> = vec![];
            for _ in 0..12 {
                let n = [1, 2, 4, 8, 8, 16, 3, 12, 24][next(9) as usize];
                // Rarely unaligned, as in a `packed` structure.
                let step = if next(8) == 0 { 1 } else { n.min(8) };
                let mut place = |n: u32| reg(next((64 - n) / step + 1) * step);
                let (d, s) = (place(n), place(n));
                let t = Num { kind: Kind::U, size: n as u8 };
                ops.push(match next(8) {
                    0 if n <= 16 => Op::Copy { d, s: Val::c(0x0123_4567_89ab_cdef_1122_3344_5566_7788), n: n as usize },
                    1 if int(n as usize).is_some() => {
                        Op::Bin { op: Bin::Add, t, u: t, d, a: Val::P(s), b: Val::c(0x0101_0101_0101_0101) }
                    }
                    4 | 5 if matches!(n, 4 | 8) => {
                        let t = Num { kind: Kind::F, size: n as u8 };
                        let c = if n == 4 { 1.5f32.to_bits() as u128 } else { 1.5f64.to_bits() as u128 };
                        Op::Bin { op: Bin::Mul, t, u: t, d, a: Val::P(s), b: Val::c(c) }
                    }
                    // The optimizer never makes the source and the destination overlap.
                    2 if n <= 4 && (s.base + n <= d.base.min(48) || s.base >= d.base.min(48) + 16) => {
                        Op::Repeat { d: reg(d.base.min(48)), s: Val::P(s), n: n as usize, count: 4 }
                    }
                    3 if n == 16 => Op::Native {
                        f: Rc::new(|a, d| unsafe {
                            std::ptr::copy(a[0], d, 16);
                            Ok(())
                        }),
                        args: [Val::P(s)].into(),
                        sizes: [16].into(),
                        d,
                        ret: 16,
                        direct: Some(Direct::Simd(Simd::Same, Num { kind: Kind::U, size: 1 })),
                    },
                    _ => Op::Copy { d, s: Val::P(s), n: n as usize },
                });
            }
            let start: [u128; 4] =
                std::array::from_fn(|_| (0..4).fold(0, |x, _| x << 32 | (next(1 << 30) as u128) << 1));
            let mut want = start;
            for op in &ops {
                let base = want.as_mut_ptr().cast();
                match op {
                    Op::Native { f, args, d, .. } => unsafe { crate::codegen::ops::native(f, args, d, base) }.unwrap(),
                    op => unsafe { pure(op, base) },
                }
            }
            let text = format!("{ops:#?}");
            ops.push(Op::Return);
            let mut got = start;
            assert!(go(ops, vec![(0, 64)], 64, &mut got));
            assert_eq!(got, want, "round {round}: {text}");
        }
    }
}
