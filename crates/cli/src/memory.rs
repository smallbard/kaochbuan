//! Allocator: the system's, except in a session.
//!
//! A session shares the memory of its base as long as it does not write to it. But `malloc` would fill the holes there,
//! a bit everywhere, and each small block would copy a 4 KB page. The small blocks of a session therefore go to an area
//! of its own, and those of the base are never freed: they cost nothing as long as they are not touched.
//!
//! The texts of the libraries also have their area: see `kaochbuan::texts`.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::{Cell, UnsafeCell},
    ptr::null_mut,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
};

use kaochbuan::texts;

/// Reserved address space, with no memory behind it as long as it is not used.
const ZONE: usize = 256 << 30;
const CHUNK: usize = 256 << 10;
/// Beyond this, `malloc` takes or gives back whole pages.
const SMALL: usize = 32 << 10;
const CLASSES: usize = 84;
/// Header of a chunk: bytes handed out, once it is full.
const HEAD: usize = 16;

pub struct Memory;
#[global_allocator]
static MEMORY: Memory = Memory;

/// Start of the area; 0 outside a session.
static START: AtomicUsize = AtomicUsize::new(0);
static NEXT: AtomicUsize = AtomicUsize::new(0);
/// Free blocks left by finished threads.
struct Lists([*mut u8; CLASSES]);
unsafe impl Send for Lists {}
static LEFT: Mutex<Lists> = Mutex::new(Lists([null_mut(); CLASSES]));

struct Local {
    free: [*mut u8; CLASSES],
    at: usize,
    end: usize,
}
thread_local! {
    static LOCAL: UnsafeCell<Local> = const { UnsafeCell::new(Local { free: [null_mut(); CLASSES], at: 0, end: 0 }) };
    static LAST: Cell<bool> = const { Cell::new(false) };
    static LEAVE: Leave = const { Leave };
}
/// Gives back the free blocks at the end of the thread.
struct Leave;
impl Drop for Leave {
    fn drop(&mut self) {
        LOCAL.with(|l| {
            let l = unsafe { &mut *l.get() };
            retire(l);
            (l.at, l.end) = (0, 0);
            let mut left = LEFT.lock().unwrap_or_else(|e| e.into_inner());
            for (mine, all) in l.free.iter_mut().zip(&mut left.0) {
                let first = std::mem::replace(mine, null_mut());
                if first.is_null() {
                    continue;
                }
                let mut last = first;
                unsafe {
                    while !(*(last as *mut *mut u8)).is_null() {
                        last = *(last as *mut *mut u8);
                    }
                    *(last as *mut *mut u8) = *all;
                }
                *all = first;
            }
        });
    }
}

/// This process shares the memory of a base.
pub fn separated() -> bool {
    START.load(Relaxed) != 0
}
/// To be called in a new session, which has a single thread. A session can itself be the base of others: they do not free
/// its blocks either.
pub fn separate() {
    let p = unsafe {
        libc::mmap(
            null_mut(),
            ZONE,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
            -1,
            0,
        )
    };
    // Without the area, everything still works, with less sharing.
    if p == libc::MAP_FAILED {
        return;
    }
    LOCAL.with(|l| {
        let l = unsafe { &mut *l.get() };
        (l.free, l.at, l.end) = ([null_mut(); CLASSES], 0, 0);
    });
    LEFT.lock().unwrap_or_else(|e| e.into_inner()).0 = [null_mut(); CLASSES];
    NEXT.store(p as usize, Relaxed);
    START.store(p as usize, Relaxed);
}

/// Gives back to the system the chunks of the area that are entirely free, and what `malloc` can give back. The other
/// threads may allocate: the blocks they hold in reserve count as used.
pub fn trim() {
    let start = START.load(Relaxed);
    if start == 0 {
        return;
    }
    let used = (NEXT.load(Relaxed) - start) / CHUNK;
    // Outside the area, which is being traversed.
    let bytes = used.max(1) * 4;
    let free = unsafe {
        libc::mmap(
            null_mut(),
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        )
    };
    if free == libc::MAP_FAILED {
        return;
    }
    let count = unsafe { std::slice::from_raw_parts_mut(free as *mut u32, used) };
    LOCAL.with(|l| {
        let l = unsafe { &mut *l.get() };
        let mut left = LEFT.lock().unwrap_or_else(|e| e.into_inner());
        let chunk = |p: *mut u8| (p as usize - start) / CHUNK;
        for c in 0..CLASSES {
            for mut p in [l.free[c], left.0[c]] {
                while !p.is_null() {
                    count[chunk(p)] += size_of(c) as u32;
                    p = unsafe { *(p as *mut *mut u8) };
                }
            }
        }
        // Everything the chunk handed out came back. Zero: it is still used for new allocations.
        for (i, n) in count.iter_mut().enumerate() {
            let given = unsafe { *((start + i * CHUNK) as *const u32) };
            *n = (*n != 0 && *n == given) as u32;
        }
        for c in 0..CLASSES {
            for list in [&mut l.free[c], &mut left.0[c]] {
                let mut p = std::mem::replace(list, null_mut());
                let mut last: *mut *mut u8 = list;
                while !p.is_null() {
                    unsafe {
                        let next = *(p as *mut *mut u8);
                        if count[chunk(p)] == 0 {
                            *last = p;
                            last = p as *mut *mut u8;
                            *last = null_mut();
                        }
                        p = next;
                    }
                }
            }
        }
        for (i, n) in count.iter().enumerate() {
            if *n != 0 {
                unsafe {
                    libc::madvise((start + i * CHUNK) as *mut _, CHUNK, libc::MADV_DONTNEED);
                }
            }
        }
    });
    unsafe {
        libc::munmap(free, bytes);
        libc::malloc_trim(0);
    }
    texts::release();
}
/// Size of the blocks of a class.
fn size_of(c: usize) -> usize {
    if c < 64 {
        (c + 1) * 16
    } else {
        let (d, k) = ((c - 64) / 4, (c - 64) % 4);
        (1024 << d) + (k + 1) * (256 << d)
    }
}
/// A chunk is full: notes what it handed out, in its header.
fn retire(l: &Local) {
    if l.end != 0 {
        unsafe {
            *((l.end - CHUNK) as *mut u32) = (l.at - (l.end - CHUNK) - HEAD) as u32;
        }
    }
}

/// Class of a size, and size of the blocks of that class: in steps of 16 up to 1 KB, then four per doubling.
fn class(n: usize) -> (usize, usize) {
    if n <= 1024 {
        let c = n.div_ceil(16).max(1);
        return (c - 1, c * 16);
    }
    let top = (n - 1).ilog2() as usize;
    let step = 1 << (top - 2);
    let k = (n - 1 - (1 << top)) / step;
    (64 + (top - 10) * 4 + k, (1 << top) + (k + 1) * step)
}
fn small(l: &Layout) -> bool {
    l.size() <= SMALL && l.align() <= 16
}
fn mine(p: *mut u8, start: usize) -> bool {
    (p as usize).wrapping_sub(start) < ZONE
}

#[cold]
fn refill(l: &mut Local, c: usize, size: usize) -> *mut u8 {
    // Registers `Leave`; refused if the thread is already finishing.
    if !LAST.replace(true) {
        let _ = LEAVE.try_with(|_| ());
    }
    if let Ok(mut left) = LEFT.try_lock()
        && !left.0[c].is_null()
    {
        let p = std::mem::replace(&mut left.0[c], null_mut());
        l.free[c] = unsafe { *(p as *mut *mut u8) };
        return p;
    }
    if l.at + size > l.end {
        let p = NEXT.fetch_add(CHUNK, Relaxed);
        if p + CHUNK > START.load(Relaxed) + ZONE {
            return null_mut();
        }
        retire(l);
        (l.at, l.end) = (p + HEAD, p + CHUNK);
    }
    let p = l.at;
    l.at += size;
    p as *mut u8
}

unsafe impl GlobalAlloc for Memory {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if let Some(p) = texts::alloc(&l) {
            return p;
        }
        if START.load(Relaxed) == 0 || !small(&l) {
            return unsafe { System.alloc(l) };
        }
        let (c, size) = class(l.size());
        LOCAL.with(|t| unsafe {
            let t = &mut *t.get();
            let p = t.free[c];
            if p.is_null() {
                return refill(t, c, size);
            }
            t.free[c] = *(p as *mut *mut u8);
            p
        })
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if texts::has(p) {
            return;
        }
        let start = START.load(Relaxed);
        if start == 0 || !small(&l) {
            return unsafe { System.dealloc(p, l) };
        }
        if !mine(p, start) {
            return;
        }
        LOCAL.with(|t| unsafe {
            let t = &mut *t.get();
            let c = class(l.size()).0;
            *(p as *mut *mut u8) = t.free[c];
            t.free[c] = p;
        });
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if START.load(Relaxed) == 0 || !small(&l) {
            return unsafe { System.alloc_zeroed(l) };
        }
        unsafe {
            let p = self.alloc(l);
            if !p.is_null() {
                p.write_bytes(0, l.size());
            }
            p
        }
    }
    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        unsafe {
            let new = Layout::from_size_align_unchecked(n, l.align());
            if (START.load(Relaxed) == 0 || !small(&l) && !small(&new)) && !texts::has(p) {
                return System.realloc(p, l, n);
            }
            if small(&l) && small(&new) && class(l.size()).0 == class(n).0 && mine(p, START.load(Relaxed)) {
                return p;
            }
            let q = self.alloc(new);
            if !q.is_null() {
                std::ptr::copy_nonoverlapping(p, q, l.size().min(n));
                self.dealloc(p, l);
            }
            q
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    #[test]
    fn classes() {
        let mut last = (0, 16);
        for n in 1..=SMALL {
            let (c, size) = class(n);
            assert!(
                size >= n && size.is_multiple_of(16) && c < CLASSES && (n <= 64 || size <= n + n / 4 + 16),
                "{n}: {c} {size}"
            );
            assert_eq!(size_of(c), size);
            assert!((c, size) == last || c == last.0 + 1 && size > last.1, "{n}");
            last = (c, size);
        }
        assert_eq!(last, (CLASSES - 1, SMALL));
    }
    /// Blocks from before and after, with several threads, in a separate process.
    #[test]
    fn session() {
        let old: Vec<Vec<u8>> = (0..2000).map(|i| vec![i as u8; i * 7 % 40000 + 1]).collect();
        let pid = unsafe { libc::fork() };
        if pid == 0 {
            separate();
            let ok = std::panic::catch_unwind(|| {
                let check = |v: &[Vec<u8>]| {
                    v.iter().enumerate().all(|(i, b)| b.len() == i * 7 % 40000 + 1 && b.iter().all(|x| *x == i as u8))
                };
                assert!(check(&old));
                for _ in 0..3 {
                    std::thread::scope(|s| {
                        for _ in 0..4 {
                            s.spawn(|| {
                                let mut v = old.clone();
                                for b in &mut v {
                                    let (n, x) = (b.len(), b[0]);
                                    b.resize(n + 5000, x);
                                    b.shrink_to(0);
                                    b.truncate(n);
                                    b.shrink_to_fit();
                                }
                                assert!(check(&v));
                                assert!(vec![0u8; 777].iter().all(|x| *x == 0));
                            });
                        }
                    });
                }
                // Live blocks in the middle of many freed blocks.
                let mut v: Vec<Vec<u8>> = (0..20000).map(|i| vec![i as u8; i % 3000 + 1]).collect();
                let mut i = 0;
                v.retain(|_| {
                    i += 1;
                    i % 997 == 0 || i > 19000
                });
                let before = v.clone();
                for _ in 0..3 {
                    trim();
                    assert!(v == before && check(&old));
                    let more: Vec<Vec<u8>> = (0..5000).map(|i| vec![!0; i % 3000 + 1]).collect();
                    assert!(v == before && more.iter().all(|b| b.iter().all(|x| *x == !0)));
                }
                drop(old);
            })
            .is_ok();
            unsafe { libc::_exit(!ok as i32) }
        }
        let mut st = 0;
        unsafe {
            libc::waitpid(pid, &mut st, 0);
        }
        assert_eq!(st, 0);
    }
    /// The texts go to a file, and what a session writes there does not reach its base.
    #[test]
    fn texts_on_the_disk() {
        let all: Vec<String> = (0..3000).map(|i| format!("{i} ").repeat(i % 700)).collect();
        for _ in 0..2 {
            let load = texts::Loading::start();
            let kept: Vec<Arc<str>> = all.iter().map(|t| load.text(t)).collect();
            assert!(!texts::has(Box::leak(Box::new(1u8))));
            drop(load);
            let at = kept[1500].as_ptr() as usize;
            assert!(kept.iter().all(|t| texts::has(t.as_ptr() as *mut u8)));
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            let file = maps.lines().find(|l| {
                let (from, to) = l.split(' ').next().unwrap().split_once('-').unwrap();
                (usize::from_str_radix(from, 16).unwrap()..usize::from_str_radix(to, 16).unwrap()).contains(&at)
            });
            assert!(file.unwrap().contains("(deleted)"), "{file:?}");

            let more = kept.clone();
            texts::release();
            let pid = unsafe { libc::fork() };
            if pid == 0 {
                let same = kept.iter().zip(&all).all(|(a, b)| **a == **b);
                // Never freed, even without any user left.
                drop((kept, more));
                unsafe { libc::_exit(!same as i32) }
            }
            let mut st = 0;
            unsafe {
                libc::waitpid(pid, &mut st, 0);
            }
            assert_eq!(st, 0);
            assert!(kept.iter().zip(&all).all(|(a, b)| **a == **b && Arc::strong_count(a) == 2));
        }
    }
}
