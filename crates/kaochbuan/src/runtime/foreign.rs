//! What the program shares with compiled code: the functions and statics of the `extern` blocks, and its own functions given
//! as pointers.
use std::path::Path;

use hir_def::{FunctionId, HasModule, Lookup, signatures::FunctionSignature};

use crate::{
    Res,
    codegen::{abi::Sig, bytecode::Entry},
    runtime::{
        ffi::Pointers,
        libs::{Lib, Libs},
        machine::{Handle, Machine},
        sync::Table,
    },
};

#[derive(Default)]
pub struct Foreign {
    pointers: Table<Pointers>,
    /// C libraries of the project.
    libs: Libs,
}
impl Foreign {
    /// This address is in a C library of the project.
    pub fn owns(&self, p: usize) -> bool {
        self.libs.owns(p)
    }
    /// Changes project for the C libraries.
    pub fn set_libs(&mut self, project: Option<&Path>) {
        self.libs = project.map_or_default(Libs::of);
    }
}

impl<'db> Machine<'db> {
    /// Code address that calls `e`, usable by compiled code.
    pub fn pointer(&self, e: &'db Entry<'db>, sig: impl FnOnce() -> Res<Sig>) -> usize {
        self.foreign.pointers.borrow_mut().get(Handle::new(self), e, sig)
    }
    /// The program uses C compiled with it.
    pub fn uses_c(&self) -> bool {
        self.locked(|| self.foreign.libs.used())
    }
    /// Address of a function of an `extern` block.
    pub fn extern_fn(&self, f: FunctionId) -> Res<usize> {
        let db = self.cx.db;
        let name = crate::front::find::symbol(db, f, FunctionSignature::of(db, f).name.as_str());
        // `std` is read with `cfg(miri)` and asks Miri for its stack: without frames, it calls it "unsupported".
        extern "C" fn no_frames(_: u64) -> usize {
            0
        }
        extern "C" fn no_frame(_: u64, _: *mut *mut ()) {}
        match name.as_str() {
            "miri_backtrace_size" => return Ok(no_frames as *const () as usize),
            "miri_get_backtrace" => return Ok(no_frame as *const () as usize),
            _ => {}
        }
        if let Some(p) = crate::runtime::stacks::replaced(&name) {
            return Ok(p);
        }
        self.c_symbol(&name, || crate::front::find::links(db, f.lookup(db).container, f.krate(db)))?
            .ok_or_else(|| format!("native function {name} not found"))
    }
    fn c_symbol(&self, name: &str, link: impl FnOnce() -> Vec<Lib>) -> Res<Option<usize>> {
        let r = self.foreign.libs.find(name, link);
        // In a base, which does not know yet for which project.
        if !self.foreign.libs.has_project() && !matches!(r, Ok(Some(_))) {
            self.preparation.lacks();
        }
        r
    }
    /// Static of an `extern` block.
    pub fn extern_static(&self, s: hir_def::StaticId) -> Res<*mut u8> {
        let i = crate::front::find::static_info(self.cx.db, s);
        // Weak linkage: the static contains the address of the symbol, or zero.
        let p = if i.symbol == "__cxa_thread_atexit_impl" {
            Some(crate::runtime::sync::at_thread_exit as *const () as usize)
        } else if i.weak {
            crate::runtime::ffi::symbol(&i.symbol)
        } else {
            self.c_symbol(&i.symbol, || {
                crate::front::find::links(self.cx.db, s.lookup(self.cx.db).container, s.krate(self.cx.db))
            })?
        };
        if i.weak {
            return Ok(Box::leak(Box::new(p.unwrap_or(0))) as *mut usize as *mut u8);
        }
        p.map(|p| p as *mut u8).ok_or_else(|| format!("symbol {} not found", i.symbol))
    }
}
