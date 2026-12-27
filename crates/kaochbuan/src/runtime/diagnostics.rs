//! Diagnostics. `KAO_TRACE=1` writes each call; `KAO_TRACE=last` keeps the last ones and the stack of each thread, and
//! writes them only on a memory fault.
use std::{
    cell::{Cell, RefCell},
    collections::VecDeque,
    sync::{Mutex, Once},
};

/// What the machine observes of its own execution.
pub struct Diagnostics {
    /// `KAO_TRACE=1`: writes each function entry to the standard error.
    trace: bool,
    /// Instructions executed by `count`.
    ops: Cell<Option<u64>>,
}
impl Default for Diagnostics {
    fn default() -> Self {
        Diagnostics { trace: std::env::var_os("KAO_TRACE").is_some(), ops: Cell::new(None) }
    }
}
impl Diagnostics {
    #[inline(always)]
    pub fn trace(&self) -> bool {
        self.trace
    }
    /// The instructions are being counted.
    #[inline(always)]
    pub fn counts(&self) -> bool {
        self.ops.get().is_some()
    }
    #[inline(always)]
    pub fn count(&self) {
        self.ops.set(self.ops.get().map(|n| n + 1));
    }
    /// Counts the instructions executed by `f`.
    pub fn during<R>(&self, f: impl FnOnce() -> R) -> (R, u64) {
        self.ops.set(Some(0));
        let r = f();
        (r, self.ops.take().unwrap_or(0))
    }
}

static TRAPS: Mutex<Vec<String>> = Mutex::new(vec![]);
pub(crate) fn note_trap(m: &str) {
    let mut traps = TRAPS.lock().unwrap_or_else(|e| e.into_inner());
    if !traps.iter().any(|t| t == m) {
        traps.push(m.to_owned());
    }
}
/// Code that could not run, and made a reloadable program panic.
pub fn traps() -> Vec<String> {
    TRAPS.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// Name of a translated function, kept as long as the machine.
type Name = *const str;

thread_local! { static CALLS: RefCell<(VecDeque<(usize, Name)>, Vec<Name>)> = const { RefCell::new((VecDeque::new(), vec![])) }; }

extern "C" fn fault(s: i32) {
    // The process is lost anyway: writing without precaution can no longer break anything.
    let _ = CALLS.try_with(|c| {
        if let Ok(c) = c.try_borrow() {
            eprintln!("memory fault (signal {s}). Last calls:");
            for (d, n) in &c.0 {
                eprintln!("{d:5} {}", unsafe { &**n });
            }
            eprintln!("stack: {}", c.1.iter().rev().take(60).map(|n| unsafe { &**n }).collect::<Vec<_>>().join(" < "));
        }
    });
    unsafe {
        libc::signal(s, libc::SIG_DFL);
        libc::raise(s);
    }
}

#[cold]
pub fn call(depth: usize, name: &str) {
    static ONCE: Once = Once::new();
    static mut END: bool = false;
    ONCE.call_once(|| {
        if std::env::var("KAO_TRACE").as_deref() == Ok("last") {
            unsafe {
                END = true;
                for s in [libc::SIGSEGV, libc::SIGBUS] {
                    libc::signal(s, fault as *const () as usize);
                }
            }
        }
    });
    if unsafe { !END } {
        eprintln!("{}{name}", " ".repeat(depth));
        return;
    }
    CALLS.with_borrow_mut(|c| {
        if c.0.len() == 40 {
            c.0.pop_front();
        }
        c.0.push_back((depth, name));
        c.1.resize(depth, "");
        c.1.push(name);
    });
}
