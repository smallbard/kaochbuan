//! The execution loop, on native memory.
use hir_ty::next_solver::GenericArgs;

use crate::{
    Res,
    codegen::{
        bytecode::*,
        generate::{To, resolve},
        ops::{lp, native, pure, rd, src},
        values::trunc,
    },
    il::*,
    runtime::{
        diagnostics::note_trap,
        machine::{Fault, Handle, Machine},
        sync::Thread,
    },
};

struct Frame<'db> {
    code: &'db Code<'db>,
    base: *mut u8,
    sp: usize,
    ret: *mut u8,
    next: u32,
    unwind: u32,
    catch: Option<(*const u8, usize)>,
}

impl<'db> Machine<'db> {
    fn push(&self, t: &Thread, code: &'db Code<'db>) -> Result<*mut u8, Fault> {
        let at = t.stacks.sp.get().next_multiple_of(code.align.max(16));
        if at + code.frame > t.stacks.end.get() {
            return Err(Fault::Error("stack exhausted".into()));
        }
        t.stacks.sp.set(at + code.frame);
        Ok(at as *mut u8)
    }
    /// Runs `e` until it returns, without recursion of the host for interpreted calls.
    pub fn exec(&self, e: &'db Entry<'db>, args: &[*const u8], ret: *mut u8) -> Result<(), Fault> {
        self.exec_in(e, args, ret, None)
    }
    /// `frame`: frame to use instead of the stack, for temporaries that outlive the call.
    pub(crate) fn exec_in(
        &self,
        e: &'db Entry<'db>,
        args: &[*const u8],
        ret: *mut u8,
        frame: Option<*mut u8>,
    ) -> Result<(), Fault> {
        let t = self.thread();
        let sp0 = t.stacks.sp.get();
        // Two versions of the loop: counting costs nothing when it is absent.
        let r = if self.diagnostics.counts() {
            self.exec_inner::<true>(e, args, ret, frame)
        } else {
            self.exec_inner::<false>(e, args, ret, frame)
        };
        t.stacks.sp.set(sp0);
        r
    }
    fn exec_inner<const COUNT: bool>(
        &self,
        e: &'db Entry<'db>,
        args: &[*const u8],
        ret: *mut u8,
        frame: Option<*mut u8>,
    ) -> Result<(), Fault> {
        unsafe {
            let mut frames: Vec<Frame<'db>> = vec![];
            let mut code = if frame.is_some() { self.code(e)? } else { self.warm(e)? };
            // The machine code puts the frames of its callees after its own, hence in the stack.
            if frame.is_some()
                && let Some(Op::Jit { .. }) = code.ops.first()
            {
                code = code.origin.get().expect("form for the interpreter");
            }
            let t = self.thread();
            let mut sp = t.stacks.sp.get();
            let mut base = match frame {
                Some(f) => f,
                None => self.push(t, code)?,
            };
            let mut out = ret;
            for (a, (o, n)) in args.iter().zip(&code.args) {
                std::ptr::copy(*a, base.add(*o as usize), *n);
            }
            for (o, _) in code.args.iter().skip(args.len()) {
                *(base.add(*o as usize) as *mut usize) = 0;
            }
            let mut pc = 0usize;
            let mut payload = [0usize; 2];
            // Enters a function; `$fill` writes the arguments in the new frame.
            macro_rules! enter { ($e:expr, $d:expr, $next:expr, $unwind:expr, $catch:expr, |$nb:ident, $nc:ident| $fill:block) => {{
                let $nc = self.warm($e).map_err(|m| self.trace(m, code, &frames))?;
                if self.program.contended() { self.pause(); }
                if self.diagnostics.trace() { crate::runtime::diagnostics::call(frames.len(), &$nc.name); }
                let dest = $d;
                let old = t.stacks.sp.get();
                let $nb = self.push(t, $nc)?;
                $fill
                frames.push(Frame { code, base, sp, ret: out, next: $next, unwind: $unwind, catch: $catch });
                code = $nc; base = $nb; sp = old; out = dest; pc = 0;
            }} }
            macro_rules! raise {
                ($u:expr) => {{
                    let mut u: u32 = $u;
                    loop {
                        if u != NONE {
                            pc = u as usize;
                            break;
                        }
                        let Some(f) = frames.pop() else {
                            t.unwound.set(payload);
                            return Err(Fault::Panic(payload_text(self, payload)));
                        };
                        t.stacks.sp.set(sp);
                        code = f.code;
                        base = f.base;
                        sp = f.sp;
                        out = f.ret;
                        u = f.unwind;
                        if let Some((data, catch)) = f.catch {
                            // `catch_unwind`: the caller is notified through its catch function.
                            let payload = Box::into_raw(Box::new(payload)) as *mut u8;
                            let Some(e) = crate::runtime::ffi::entry_of(catch) else {
                                return Err(Fault::Error("native catch".into()));
                            };
                            static mut VOID: [u8; 16] = [0; 16];
                            enter!(e, (&raw mut VOID) as *mut u8, f.next, NONE, None, |nb, nc| {
                                *(nb.add(nc.args[0].0 as usize) as *mut *const u8) = data;
                                *(nb.add(nc.args[1].0 as usize) as *mut *mut u8) = payload;
                            });
                            break;
                        }
                    }
                }};
            }
            macro_rules! leave {
                () => {{
                    std::ptr::copy(base, out, code.ret);
                    let Some(f) = frames.pop() else { return Ok(()) };
                    if f.catch.is_some() {
                        (out as *mut u32).write_unaligned(0);
                    }
                    t.stacks.sp.set(sp);
                    code = f.code;
                    base = f.base;
                    sp = f.sp;
                    out = f.ret;
                    pc = f.next as usize;
                }};
            }
            // Arguments of an ordinary call.
            macro_rules! fill {
                ($args:expr, $nb:ident, $nc:ident) => {{
                    let args_len = $args.len();
                    for (v, (o, n)) in $args.iter().zip(&$nc.args) {
                        let mut c = 0;
                        std::ptr::copy(src(v, base, &mut c), $nb.add(*o as usize), *n);
                    }
                    // Location of the caller unknown through a pointer or a virtual table: nothing else can be missing.
                    debug_assert!($nc.args.len() <= args_len + 1);
                    for (o, _) in $nc.args.iter().skip(args_len) {
                        *($nb.add(*o as usize) as *mut usize) = 0;
                    }
                }};
            }
            loop {
                debug_assert!(pc < code.ops.len());
                // Jumps always target the start of a block, and each block ends with a jump.
                let op = code.ops.get_unchecked(pc);
                pc += 1;
                if COUNT {
                    self.diagnostics.count();
                }
                match op {
                    Op::Jump(t) => pc = *t as usize,
                    Op::Yield => {
                        if self.program.contended() {
                            self.pause();
                        }
                    }
                    Op::Loop(to) => {
                        pc = *to as usize;
                        if self.program.contended() {
                            self.pause();
                        }
                        if code.hits.tick() > self.tiers.hot_loop() {
                            code.hits.set(0);
                            // The new frame extends the old one: the registers stay in place.
                            let new = self.speed_up(code.entry.get().unwrap(), code);
                            let start = base as usize;
                            if let Some((_, to)) = new.osr.iter().find(|r| r.0 == *to)
                                && start >= t.stacks.start.get()
                                && start + new.frame <= t.stacks.end.get()
                            {
                                code = new;
                                pc = *to as usize;
                                t.stacks.sp.set(start + new.frame);
                            }
                        }
                    }
                    Op::Fast { f, k } => {
                        f(base, k);
                        // Fast operations often follow each other: no need to go through the dispatch again.
                        while let Op::Fast { f, k } = code.ops.get_unchecked(pc) {
                            pc += 1;
                            if COUNT {
                                self.diagnostics.count();
                            }
                            f(base, k);
                        }
                    }
                    Op::FastBr { f, k, yes, no } => pc = if f(base, k) { *yes } else { *no } as usize,
                    Op::FastOv { f, k, fail } => {
                        if f(base, k) {
                            pc = *fail as usize;
                        }
                    }
                    Op::FastAssert { f, k, expected, fail } => {
                        if f(base, k) != *expected {
                            pc = *fail as usize;
                        }
                    }
                    Op::Switch { a, t, cases, other } => {
                        let x = rd(a, base, t.size);
                        pc = cases.iter().find(|c| trunc(c.0, t.size) == x).map_or(*other, |c| c.1) as usize;
                    }
                    Op::Assert { a, expected, fail } => {
                        if (rd(a, base, 1) != 0) != *expected {
                            pc = *fail as usize;
                        }
                    }
                    Op::Call { e, args, d, next, unwind, .. } => {
                        enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                            fill!(args, nb, nc);
                        });
                    }
                    Op::CallPtr { f, args, d, next, unwind, sig, seen, .. } => {
                        let target = rd(f, base, 8) as usize;
                        let Some(e) = crate::runtime::ffi::entry_of(target) else {
                            self.call_native(target, sig, args, d, base).map_err(|m| self.trace(m, code, &frames))?;
                            pc = *next as usize;
                            continue;
                        };
                        if seen.get().is_none() {
                            seen.set(Some(e));
                        }
                        enter!(e, lp(d, base).0, *next, *unwind, None, |nb, nc| {
                            fill!(args, nb, nc);
                        });
                    }
                    Op::CallDyn(y) => {
                        let mut c = 0;
                        let vt = match (&y.args[0], y.by_value) {
                            (Val::P(p), true) => lp(p, base).1,
                            (v, _) => (src(v, base, &mut c) as *const usize).add(1).read_unaligned(),
                        };
                        let e = match y.seen.find(vt) {
                            Some(e) => e,
                            None => self.virtual_target(y, vt).map_err(|m| self.trace(m, code, &frames))?,
                        };
                        enter!(e, lp(&y.d, base).0, y.next, y.unwind, None, |nb, nc| {
                            fill!(y.args, nb, nc);
                        });
                    }
                    Op::DropAt { e, p, next, unwind } => {
                        let (a, m) = lp(p, base);
                        let e = match e {
                            Some(e) => *e,
                            None => {
                                let d = (*(m as *const VTable<'db>)).drop;
                                if d == 0 {
                                    pc = *next as usize;
                                    continue;
                                }
                                crate::runtime::ffi::entry_of(d)
                                    .ok_or_else(|| Fault::Error("native destructor".into()))?
                            }
                        };
                        enter!(e, base, *next, *unwind, None, |nb, nc| {
                            // Code replaced by an error has no parameters.
                            if let Some(&(o, n)) = nc.args.first() {
                                let s = nb.add(o as usize) as *mut usize;
                                *s = a as usize;
                                if n == 16 {
                                    *s.add(1) = m;
                                }
                            }
                        });
                    }
                    Op::Native { f, args, d, .. } => {
                        if let Err(m) = native(f, args, d, base) {
                            return Err(match t.exiting.take() {
                                Some(c) => Fault::Exit(c),
                                None => self.trace(m, code, &frames),
                            });
                        }
                    }
                    Op::Catch { args, d, next } => {
                        let (f, data, catch) = (rd(&args[0], base, 8), rd(&args[1], base, 8), rd(&args[2], base, 8));
                        // 1 if the call panics: written ahead of time, corrected on normal return by `Return`.
                        (lp(d, base).0 as *mut u32).write_unaligned(1);
                        let Some(e) = crate::runtime::ffi::entry_of(f as usize) else {
                            return Err(Fault::Error("catch_unwind on a native function".into()));
                        };
                        enter!(
                            e,
                            lp(d, base).0,
                            *next,
                            NONE,
                            Some((data as usize as *const u8, catch as usize)),
                            |nb, nc| {
                                *(nb.add(nc.args[0].0 as usize) as *mut u64) = data as u64;
                            }
                        );
                    }
                    Op::Raise { a, unwind } => {
                        let p = rd(a, base, 16);
                        payload = [p as usize, (p >> 64) as usize];
                        if std::env::var_os("KAO_STACK").is_some() {
                            eprintln!("panic: {:?}", self.trace(String::new(), code, &frames));
                        }
                        raise!(*unwind);
                    }
                    Op::Return => leave!(),
                    Op::Resume => raise!(NONE),
                    Op::Unreachable => {
                        return Err(self.trace("unreachable instruction executed".into(), code, &frames));
                    }
                    Op::Failed => {
                        let m = crate::codegen::jit::error();
                        return Err(match t.exiting.take() {
                            Some(c) => Fault::Exit(c),
                            None => self.trace(m, code, &frames),
                        });
                    }
                    Op::Jit { f, entry } => {
                        let f: extern "C" fn(*mut u8, u32, *const Thread) -> u32 = std::mem::transmute(*f);
                        let r = f(base, *entry, t);
                        if r == crate::codegen::jit::DONE {
                            leave!();
                            continue;
                        }
                        pc = r as usize;
                        // Pending direct calls: their frames become those of the interpreter.
                        let mut recs = t.recs.borrow_mut();
                        while let Some(r) = recs.pop() {
                            let (next, unwind) = match &code.ops[pc] {
                                Op::Call { next, unwind, .. }
                                | Op::CallPtr { next, unwind, .. }
                                | Op::DropAt { next, unwind, .. } => (*next, *unwind),
                                Op::CallDyn(y) => (y.next, y.unwind),
                                _ => unreachable!("pending call"),
                            };
                            frames.push(Frame { code, base, sp, ret: out, next, unwind, catch: None });
                            (code, base, sp, out, pc) =
                                (&*(r.code as *const Code<'db>), r.base, r.sp, r.out, r.pc as usize);
                        }
                    }
                    Op::Tick(b) => {
                        if self.program.contended() {
                            self.pause();
                        }
                        if code.hits.tick() > self.tiers.jit_after()
                            && let Some(n) = self.compile(code)
                            && let Some((_, to)) = n.heads.iter().find(|h| h.0 == *b)
                            && (t.stacks.start.get()..t.stacks.end.get()).contains(&(base as usize))
                        {
                            code = n;
                            pc = *to as usize;
                        }
                    }
                    Op::Trap(m) => {
                        let Some((e, text)) = self.trap_panic(m) else {
                            return Err(self.trace(m.clone(), code, &frames));
                        };
                        enter!(e, base, NONE, NONE, None, |nb, nc| {
                            *(nb.add(nc.args[0].0 as usize) as *mut [usize; 2]) = text;
                            for (o, _) in nc.args.iter().skip(1) {
                                *(nb.add(*o as usize) as *mut usize) = 0;
                            }
                        });
                    }
                    op => pure(op, base),
                }
            }
        }
    }
    /// Calls a function pointer that does not come from the machine.
    #[cold]
    unsafe fn call_native(
        &self,
        target: usize,
        sig: &Res<crate::codegen::abi::Sig>,
        args: &[Val],
        d: &Lp,
        base: *mut u8,
    ) -> Res<()> {
        let (mut c, mut p) = ([0u128; 16], [std::ptr::null_mut::<u8>(); 16]);
        let s = sig.as_ref().map_err(|m| format!("native pointer: {m}"))?;
        unsafe {
            for (i, v) in args.iter().enumerate() {
                p[i] = src(v, base, &mut c[i]) as *mut u8;
            }
            s.call(Handle::new(self), target, &p, lp(d, base).0)
        }
    }
    /// Finds, and remembers, the method behind a virtual table met for the first time at this call site.
    #[cold]
    unsafe fn virtual_target(&self, y: &Dyn<'db>, vt: usize) -> Res<&'db Entry<'db>> {
        let table = unsafe { &*(vt as *const VTable<'db>) };
        self.locked(|| {
            let ga = GenericArgs::new_from_iter(
                y.ga.iter().enumerate().map(|(i, a)| if i == 0 { table.ty.into() } else { a }),
            );
            let To::Inst(i) = resolve(&self.cx, y.f, ga)? else { return Err("native virtual target".into()) };
            let e = match table.old.get() {
                Some(o) => self.old_method(o, i),
                None => self.entry(i),
            };
            y.seen.push(vt, e);
            Ok(e)
        })
    }
    /// If the program can be reloaded, code that cannot run is a panic: `core::panicking::panic`, and its text.
    #[cold]
    fn trap_panic(&self, m: &str) -> Option<(&'db Entry<'db>, [usize; 2])> {
        if !self.live {
            return None;
        }
        note_trap(m);
        self.locked(|| {
            let f = crate::front::find::function(self.cx.db, base_db::LangCrateOrigin::Core, &["panicking", "panic"])?;
            let text = format!("code that cannot run: {m}");
            Some((self.entry(Inst::Fn(f, GenericArgs::empty())), [self.leak(text.as_bytes()) as usize, text.len()]))
        })
    }
    fn trace(&self, m: String, code: &Code<'db>, frames: &[Frame<'db>]) -> Fault {
        let at: Vec<&str> = std::iter::once(code.name.as_str())
            .chain(frames.iter().rev().map(|f| f.code.name.as_str()))
            .take(std::env::var("KAO_STACK").ok().and_then(|n| n.parse().ok()).unwrap_or(6))
            .collect();
        Fault::Error(format!("{m} [stack: {}]", at.join(" < ")))
    }
}

/// Text of an uncaught panic, if its payload is a string.
fn payload_text(m: &Machine<'_>, p: [usize; 2]) -> String {
    use hir_ty::next_solver::TyKind;
    use rustc_type_ir::inherent::IntoKind;
    let ty = unsafe { (*(p[1] as *const VTable<'_>)).ty };
    match ty.kind() {
        TyKind::Ref(_, t, _) if matches!(t.kind(), TyKind::Str) => unsafe { (*(p[0] as *const &str)).to_owned() },
        // Same version of the library in the machine and in the program, hence the same layout: `text_payload` also relies on it.
        TyKind::Adt(a, _) if m.locked(|| crate::front::find::string(m.cx.db)) == Some(a.def_id()) => unsafe {
            (*(p[0] as *const String)).clone()
        },
        _ => format!("payload of type {}", m.locked(|| format!("{ty:?}"))),
    }
}
