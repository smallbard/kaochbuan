//! Words shared by the threads of the program without a lock.
use std::{
    cell::Cell,
    marker::PhantomData,
    sync::{
        Mutex,
        atomic::{
            AtomicU32, AtomicUsize,
            Ordering::{Acquire, Relaxed, Release, SeqCst},
        },
    },
};

/// Value of a word, read and replaced by several threads. The machine code reads it directly.
#[repr(transparent)]
pub struct Shared<T>(AtomicUsize, PhantomData<Cell<T>>);
pub trait Word: Copy {
    fn word(self) -> usize;
    /// # Safety
    /// `w` must come from `word`.
    unsafe fn from(w: usize) -> Self;
}
impl Word for usize {
    fn word(self) -> usize {
        self
    }
    unsafe fn from(w: usize) -> usize {
        w
    }
}
impl Word for bool {
    fn word(self) -> usize {
        self as usize
    }
    unsafe fn from(w: usize) -> bool {
        w != 0
    }
}
impl<T> Word for Option<&T> {
    fn word(self) -> usize {
        self.map_or(0, |p| p as *const T as usize)
    }
    unsafe fn from(w: usize) -> Self {
        unsafe { (w as *const T).as_ref() }
    }
}
impl<T: Word> Shared<T> {
    pub fn new(v: T) -> Self {
        Shared(AtomicUsize::new(v.word()), PhantomData)
    }
    #[inline(always)]
    pub fn get(&self) -> T {
        unsafe { T::from(self.0.load(Acquire)) }
    }
    /// Everything written before is visible to whoever reads the new value.
    #[inline(always)]
    pub fn set(&self, v: T) {
        self.0.store(v.word(), Release);
    }
    pub fn replace(&self, v: T) -> T {
        unsafe { T::from(self.0.swap(v.word(), SeqCst)) }
    }
}
impl<T: Word> Default for Shared<T> {
    fn default() -> Self {
        Shared(AtomicUsize::new(0), PhantomData)
    }
}
/// Counter of passes. All of them are side by side, away from what they count: a session that shares the code of its base
/// would otherwise copy a page of it for almost each function that it runs.
pub struct Count(&'static AtomicU32);
impl Count {
    /// Counts a pass. Two threads may count only one: it is only a usage measurement.
    #[inline(always)]
    pub fn tick(&self) -> u32 {
        let n = self.0.load(Relaxed) + 1;
        self.0.store(n, Relaxed);
        n
    }
    #[inline(always)]
    pub fn set(&self, n: u32) {
        self.0.store(n, Relaxed);
    }
}
impl Default for Count {
    fn default() -> Self {
        static FREE: Mutex<&[AtomicU32]> = Mutex::new(&[]);
        let mut free = FREE.lock().unwrap_or_else(|e| e.into_inner());
        if free.is_empty() {
            *free = Box::leak((0..1 << 14).map(|_| AtomicU32::new(0)).collect());
        }
        let (first, rest) = free.split_first().expect("filled above");
        *free = rest;
        Count(first)
    }
}
