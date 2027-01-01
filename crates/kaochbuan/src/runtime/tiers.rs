//! From one form of a function to the next: when to optimize it, then to compile it to machine code.
use std::{cell::Cell, collections::HashMap, time::Duration};

use crate::{
    Res,
    codegen::{
        bytecode::{Code, Entry, Jit, Op},
        opt,
    },
    runtime::{machine::Machine, sync::Table},
};

const HOT_CALL: u32 = 50;
const HOT_LOOP: u32 = 200;
const HOT_JIT: u32 = 1000;
/// How many times a function can be optimized again.
const ROUNDS: u8 = 3;

/// When a function changes form, and what was done so far.
pub struct Tiers<'db> {
    /// False with `KAO_NO_OPT=1`, or for a complete trace.
    optimize: bool,
    /// Calls and loop turns before optimizing.
    hot: (u32, u32),
    /// Calls and loop turns of the optimized code before compiling; `KAO_NO_JIT=1` forbids it.
    jit_after: u32,
    /// Waits for each compilation: for the tests.
    jit_wait: bool,
    /// Optimizations requested, and their total duration.
    optimized: Cell<(u32, Duration)>,
    compiled: Cell<u32>,
    /// Functions being optimized.
    busy: Table<Vec<&'db Entry<'db>>>,
    /// For a function that was not hot yet, by address: those that call it and were optimized without it, and whether
    /// it had already been called.
    missed: Table<HashMap<usize, Vec<(&'db Entry<'db>, bool)>>>,
    /// Number of reloads.
    reloads: Cell<u64>,
}
impl Default for Tiers<'_> {
    fn default() -> Self {
        Tiers {
            optimize: std::env::var_os("KAO_NO_OPT").is_none() && std::env::var_os("KAO_TRACE").is_none(),
            hot: (HOT_CALL, HOT_LOOP),
            jit_after: if std::env::var_os("KAO_NO_JIT").is_some() { u32::MAX } else { HOT_JIT },
            jit_wait: false,
            optimized: Default::default(),
            compiled: Default::default(),
            busy: Default::default(),
            missed: Default::default(),
            reloads: Default::default(),
        }
    }
}
impl Tiers<'_> {
    /// From the second call or loop turn on.
    pub fn eager(&mut self) {
        self.hot = (1, 1);
        if self.jit_after != u32::MAX {
            self.jit_after = 1;
            self.jit_wait = true;
        }
    }
    /// Loop turns before optimizing.
    #[inline(always)]
    pub fn hot_loop(&self) -> u32 {
        self.hot.1
    }
    /// Calls and loop turns before compiling.
    #[inline(always)]
    pub fn jit_after(&self) -> u32 {
        self.jit_after
    }
    /// The code of the functions is about to change.
    pub fn reloading(&self) {
        self.reloads.set(self.reloads.get() + 1);
    }
    pub fn compiled(&self) -> u32 {
        self.compiled.get()
    }
    /// Number of optimizations requested, and their total duration.
    pub fn optimized(&self) -> (u32, Duration) {
        self.optimized.get()
    }
}

impl<'db> Machine<'db> {
    /// Like `code`, optimizing the functions that are often called.
    #[inline(always)]
    pub fn warm(&self, e: &'db Entry<'db>) -> Res<&'db Code<'db>> {
        let Some(c) = e.code() else { return self.first(e) };
        if c.opt.is_some() {
            if self.tiers.jit_after != u32::MAX
                && c.hits.tick() > self.tiers.jit_after
                && let Some(n) = self.improve(e, c).or_else(|| self.compile(c))
            {
                return Ok(n);
            }
            return Ok(c);
        }
        Ok(if c.hits.tick() > self.tiers.hot.0 {
            c.hits.set(0);
            self.speed_up(e, c)
        } else {
            c
        })
    }
    /// Optimizes a compiled function again, if it was done too early: a function with several loops becomes hot in the
    /// first one, when what the next ones call has never run. These calls would stay calls forever. The old machine code
    /// remains in service until the new one is ready.
    #[cold]
    fn improve(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> Option<&'db Code<'db>> {
        if !e.again.get() && c.next.get().is_none() || !c.settled.get() {
            return None;
        }
        self.locked(|| {
            if c.stale.get() || !e.code().is_some_and(|k| std::ptr::eq(k, c)) {
                return None;
            }
            let now = self.tiers.reloads.get();
            // A form prepared before a reload may contain the old version of another function.
            let n = match c.next.get().filter(|n| n.1 == now) {
                Some((n, _)) => n,
                None => {
                    e.again.set(false);
                    e.rounds.set(e.rounds.get() + 1);
                    let mut base = c;
                    while let Some(k) = base.origin.get() {
                        base = k;
                    }
                    let n = self.optimize(e, base, c);
                    c.next.set(n.map(|n| (n, now)));
                    n.unwrap_or(c)
                }
            };
            if !n.settled.get() {
                self.compile_alone(n);
            }
            if n.settled.get() {
                c.next.set(None);
                if let Some(n) = n.machine.get() {
                    return Some(n);
                }
                // It cannot be compiled: the old one stays.
                e.publish(c);
            } else {
                // Next look at the next call.
                c.hits.set(self.tiers.jit_after);
            }
            Some(c)
        })
    }
    /// This function is hot: those that were optimized without it will be again, at their next call.
    fn notify(&self, e: &'db Entry<'db>, c: &Code<'db>) {
        let small = c.opt.as_ref().is_some_and(|o| o.weight <= opt::SMALL);
        for (f, called) in self.tiers.missed.borrow_mut().remove(&(e as *const _ as usize)).unwrap_or_default() {
            // Called directly already, and too large to be copied: nothing to gain.
            if (small || !called)
                && f.rounds.get() < ROUNDS
                && let Some(c) = f.code()
                && c.opt.is_some()
            {
                f.again.set(true);
                self.recall(f, c);
            }
        }
    }
    /// Brings the next call of `e` to `improve`, even if it comes from machine code.
    fn recall(&self, e: &'db Entry<'db>, c: &'db Code<'db>) {
        if c.settled.get() {
            c.hits.set(self.tiers.jit_after);
            e.door.set(crate::codegen::bytecode::refuse as *const () as usize);
        }
    }
    /// Asks for the machine code of an optimized function, or takes it if it is ready.
    #[cold]
    pub fn compile(&self, c: &'db Code<'db>) -> Option<&'db Code<'db>> {
        // Next look soon.
        c.hits.set(self.tiers.jit_after.saturating_sub(100));
        // Another frame may already have taken the machine code. Without the lock: this keeps happening as long as the
        // interpreter calls this code.
        if !c.settled.get() {
            self.locked(|| self.compile_alone(c));
        }
        if c.stale.get() { None } else { c.machine.get() }
    }
    pub(crate) fn compile_alone(&self, c: &'db Code<'db>) {
        if c.stale.get() || c.settled.get() {
            return;
        }
        let mut j = c.jit.borrow_mut();
        if let Jit::No = *j {
            match crate::codegen::jit::build(c, self.program.asked(), self.changes.epoch()) {
                Some(p) => *j = Jit::Pending(Box::new(p)),
                None => return c.settled.set(true),
            }
        }
        let Jit::Pending(p) = &*j else { return };
        // Before `take`: an answer that arrives in between is for the next time.
        let finished = p.finished();
        let Some(n) = p.take(self.tiers.jit_wait) else {
            return if finished {
                c.settled.set(true);
            };
        };
        *j = Jit::No;
        let Some(e) = c.entry.get() else { return c.settled.set(true) };
        n.entry.set(Some(e));
        n.origin.set(Some(c));
        // Can be called directly, if the arguments are where its callers have always put them.
        if e.shape.get().is_none_or(|s| s == n.shape()) {
            e.fix(&n);
            if let Some(Op::Jit { f, .. }) = n.ops.first() {
                n.addr.set(*f);
            }
        }
        let n: &'db Code<'db> = Box::leak(Box::new(n));
        n.home.expect("machine code").set(n as *const Code<'db> as usize);
        self.tiers.compiled.set(self.tiers.compiled.get() + 1);
        e.publish(n);
        // In this order: whoever sees `settled` also sees the code.
        c.machine.set(Some(n));
        c.settled.set(true);
        if e.again.get() {
            self.recall(e, n);
        }
        self.notify(e, n);
    }
    /// Optimizes a function, after those it calls and that have already been used.
    #[cold]
    pub(crate) fn speed_up(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> &'db Code<'db> {
        if self.tiers.optimize && !c.stale.get() { self.locked(|| self.speed_up_alone(e, c)) } else { c }
    }
    fn speed_up_alone(&self, e: &'db Entry<'db>, c: &'db Code<'db>) -> &'db Code<'db> {
        if !self.tiers.optimize || c.stale.get() {
            return c;
        }
        if let Some(b) = &self.bridge {
            b.ask(self, e);
        }
        // Already done, by a call or from another frame.
        if let Some(n) = e.code()
            && n.opt.is_some()
        {
            return n;
        }
        let Some(n) = self.optimize(e, c, c) else { return c };
        e.publish(n);
        n
    }
    /// Optimizes the base code `c`, without publishing the result. `from`: the form that the new one replaces.
    fn optimize(&self, e: &'db Entry<'db>, c: &'db Code<'db>, from: &'db Code<'db>) -> Option<&'db Code<'db>> {
        let start = std::time::Instant::now();
        let nested = self.tiers.busy.borrow().len();
        self.tiers.busy.borrow_mut().push(e);
        let mut ir = opt::build(c);
        for f in ir.calls() {
            let Some(k) = f.code() else { continue };
            if k.opt.is_none() && k.ops.len() < 400 && !self.tiers.busy.borrow().iter().any(|b| std::ptr::eq(*b, f)) {
                self.speed_up(f, k);
            }
        }
        self.tiers.busy.borrow_mut().pop();
        // `KAO_OPT_MAX=n`: stops after n functions, to isolate a defect of the optimizer.
        if let Some(max) = std::env::var("KAO_OPT_MAX").ok().and_then(|v| v.parse::<usize>().ok()) {
            static DONE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = DONE.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
            if n > max {
                return None;
            }
            if n == max {
                eprintln!("last optimized: {}", c.name);
            }
        }
        ir.inline(&|e| self.editable(&e.inst));
        ir.optimize(c.ret);
        if self.tiers.jit_after != u32::MAX && e.rounds.get() < ROUNDS {
            let mut missed = self.tiers.missed.borrow_mut();
            for f in ir.calls() {
                if f.code().is_none_or(|k| k.opt.is_none()) && !std::ptr::eq(e, f) {
                    let l = missed.entry(f as *const _ as usize).or_default();
                    if !l.iter().any(|k| std::ptr::eq(k.0, e)) {
                        l.push((e, f.code().is_some()));
                    }
                }
            }
        }
        let n: &'db Code<'db> = {
            let mut n = ir.emit(c);
            n.shrink();
            Box::leak(Box::new(n))
        };
        // `KAO_CODE=name`: code before and after optimization.
        if std::env::var("KAO_CODE").is_ok_and(|v| v == c.name) {
            for (title, c) in [("base", c), ("optimized", n)] {
                eprintln!("== {} ({title}), frame {}", c.name, c.frame);
                for (i, op) in c.ops.iter().enumerate() {
                    eprintln!("{i:>4}  {op:?}");
                }
            }
        }
        if nested == 0 {
            let (n, t) = self.tiers.optimized.get();
            self.tiers.optimized.set((n + 1, t + start.elapsed()));
        }
        n.entry.set(Some(e));
        // All the previous forms follow: a reload withdraws them together.
        n.origin.set(Some(from));
        Some(n)
    }
}
