//! `core::panic::Location` of the `#[track_caller]` calls, filled in at the first read.
use std::collections::{HashMap, HashSet};

use hir_def::{FunctionId, hir::ExprId};
use hir_ty::InferBodyId;

use crate::{
    Res,
    codegen::shared::Shared,
    runtime::{machine::Machine, sync::Table},
};

/// Same beginning as `core::panic::Location`: the file name, the line and the column.
#[repr(C)]
struct Location<'db> {
    file: *const u8,
    len: usize,
    line: u32,
    col: u32,
    owner: InferBodyId<'db>,
    expr: ExprId,
}
#[repr(C)]
struct Unknown {
    file: &'static str,
    line: u32,
    col: u32,
}

#[derive(Default)]
pub struct Locations<'db> {
    /// Locations given to the calls, by owner and expression.
    all: Table<HashMap<(InferBodyId<'db>, ExprId), *mut u8>>,
    /// Functions already looked at: are they `#[track_caller]`?
    tracked: Table<HashMap<FunctionId, bool>>,
}
impl<'db> Locations<'db> {
    /// Goes through the owners of the locations.
    pub fn each_owner(&self, mut f: impl FnMut(InferBodyId<'db>)) {
        self.all.borrow().keys().for_each(|k| f(k.0));
    }
    /// Address of each location, with its owner and its expression.
    pub fn places(&self) -> Vec<(InferBodyId<'db>, ExprId, *mut u8)> {
        self.all.borrow().iter().map(|((o, e), p)| (*o, *e, *p)).collect()
    }
    pub fn retain(&self, keep: impl Fn(InferBodyId<'db>) -> bool) {
        self.all.borrow_mut().retain(|(o, _), _| keep(*o));
    }
    /// Goes through the functions whose attributes were looked at.
    pub fn each_function(&self, f: impl FnMut(FunctionId)) {
        self.tracked.borrow().keys().copied().for_each(f);
    }
    pub fn retain_functions(&self, keep: impl Fn(FunctionId) -> bool) {
        self.tracked.borrow_mut().retain(|f, _| keep(*f));
    }
}

impl<'db> Machine<'db> {
    pub fn tracked(&self, f: FunctionId) -> bool {
        *self
            .locations
            .tracked
            .borrow_mut()
            .entry(f)
            .or_insert_with(|| crate::front::find::is_track_caller(self.cx.db, f))
    }
    /// Place reserved for the location of an expression, after its origin: (owner, expression).
    pub fn location(&self, owner: InferBodyId<'db>, e: ExprId) -> *const u8 {
        *self.locations.all.borrow_mut().entry((owner, e)).or_insert_with(|| {
            Box::leak(Box::new(Location { file: std::ptr::null(), len: 0, line: 0, col: 0, owner, expr: e }))
                as *mut Location<'_> as *mut u8
        })
    }
    /// Writes `&'static Location` in `d`.
    pub fn fill_location(&self, a: *const u8, d: *mut u8) -> Res<()> {
        static NOWHERE: Unknown = Unknown { file: "<unknown>", line: 0, col: 0 };
        unsafe {
            let p = *(a as *const *mut Location<'db>);
            if p.is_null() {
                *(d as *mut *const Unknown) = &NOWHERE;
                return Ok(());
            }
            // The name is written last: if it is there, so is the rest.
            let ready = &*((&raw const (*p).file) as *const Shared<usize>);
            if ready.get() == 0 {
                self.locked(|| {
                    if ready.get() != 0 {
                        return;
                    }
                    let (file, line, col) = self.position((*p).owner, (*p).expr).unwrap_or(("<unknown>".into(), 0, 0));
                    ((*p).len, (*p).line, (*p).col) = (file.len(), line, col);
                    ready.set(self.leak(file.as_bytes()) as usize);
                });
            }
            *(d as *mut *mut Location<'db>) = p;
        }
        Ok(())
    }
    /// Gives the locations already read the real name of their file. No program must be running.
    pub fn relocate(&self) {
        self.locked(|| self.relocate_alone());
    }
    fn relocate_alone(&self) {
        for p in self.locations.all.borrow().values() {
            let p = *p as *mut Location<'db>;
            unsafe {
                if (*p).file.is_null() {
                    continue;
                }
                let old = std::str::from_utf8_unchecked(std::slice::from_raw_parts((*p).file, (*p).len));
                let new = hir_expand::real(old.as_ref()).to_string_lossy().into_owned();
                if new != old {
                    ((*p).file, (*p).len) = (self.leak(new.as_bytes()), new.len());
                }
            }
        }
    }
    /// Forgets the locations already read: they will be computed again in the new sources. No program must be running.
    pub(crate) fn unlocate(&self) {
        for p in self.locations.all.borrow().values() {
            unsafe {
                (*(*p as *mut Location<'db>)).file = std::ptr::null();
            }
        }
    }
    /// Recomputes in place the locations already read of the moved bodies, and freezes those of the replaced bodies.
    pub fn move_locations(&self, moved: &HashSet<InferBodyId<'db>>, changed: &HashSet<InferBodyId<'db>>) {
        self.locations.all.borrow_mut().retain(|(o, _), p| unsafe {
            if !moved.contains(o) {
                return true;
            }
            let p = *p as *mut Location<'db>;
            if changed.contains(o) {
                if (*p).file.is_null() {
                    let f = "<old version>";
                    ((*p).file, (*p).len) = (f.as_ptr(), f.len());
                }
                return false;
            }
            if !(*p).file.is_null()
                && let Some((_, line, col)) = self.position(*o, (*p).expr)
            {
                ((*p).line, (*p).col) = (line, col);
            }
            true
        });
    }
    /// File, line and column of an expression; for a macro, those of its call.
    fn position(&self, owner: InferBodyId<'db>, e: ExprId) -> Option<(String, u32, u32)> {
        let db = self.cx.db;
        let InferBodyId::DefWithBodyId(id) = owner else { return None };
        let (_, map) = hir_def::expr_store::Body::with_source_map(db, id);
        let src = map.expr_syntax(e).ok()?;
        let range = src.map(|p| p.text_range());
        let (file, start) = match range.original_node_file_range_rooted_opt(db) {
            Some(at) => (at.file_id, at.range.start().into()),
            None => {
                let call = range.file_id.macro_file()?;
                let inner = call.expansion_span_map(db).span_at(range.value.start()).ctx.outer_expn(db);
                hir_expand::builtin::call_place(db, inner.map_or(call, Into::into))
            }
        };
        let file = file.file_id(db);
        let text = db.file_text(file).text(db);
        let before = &text[..start];
        let path = db
            .source_root(db.file_source_root(file).source_root_id(db))
            .source_root(db)
            .path_for_file(&file)?
            .to_string();
        let line = before.bytes().filter(|b| *b == b'\n').count() as u32 + 1;
        Some((
            hir_expand::real(path.as_ref()).to_string_lossy().into_owned(),
            line,
            before.rsplit('\n').next()?.chars().count() as u32 + 1,
        ))
    }
}
