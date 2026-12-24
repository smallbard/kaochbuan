//! Allocateur : celui du système, sauf dans une session.
//!
//! Une session partage la mémoire de sa base tant qu'elle n'y écrit pas. Or `malloc` y remplirait les trous, un peu
//! partout, et chaque petit bloc ferait recopier une page de 4 Ko. Les petits blocs d'une session vont donc dans une
//! zone à elle, et ceux de la base ne sont jamais rendus : ils ne coûtent rien tant qu'on n'y touche pas.
use std::{alloc::{GlobalAlloc, Layout, System}, cell::{Cell, UnsafeCell}, ptr::null_mut, sync::{Mutex, atomic::{AtomicUsize, Ordering::Relaxed}}};

/// Espace d'adresses réservé, sans mémoire derrière tant qu'il ne sert pas.
const ZONE: usize = 256 << 30;
const CHUNK: usize = 256 << 10;
/// Au-delà, `malloc` prend ou rend des pages entières.
const SMALL: usize = 32 << 10;
const CLASSES: usize = 84;
/// En-tête d'un morceau : octets donnés, une fois qu'il est plein.
const HEAD: usize = 16;

pub struct Memory;
#[global_allocator]
static MEMORY: Memory = Memory;

/// Début de la zone ; 0 hors d'une session.
static START: AtomicUsize = AtomicUsize::new(0);
static NEXT: AtomicUsize = AtomicUsize::new(0);
/// Blocs libres laissés par des threads terminés.
struct Lists([*mut u8; CLASSES]);
unsafe impl Send for Lists {}
static LEFT: Mutex<Lists> = Mutex::new(Lists([null_mut(); CLASSES]));

struct Local { free: [*mut u8; CLASSES], at: usize, end: usize }
thread_local! {
    static LOCAL: UnsafeCell<Local> = const { UnsafeCell::new(Local { free: [null_mut(); CLASSES], at: 0, end: 0 }) };
    static LAST: Cell<bool> = const { Cell::new(false) };
    static LEAVE: Leave = const { Leave };
}
/// Rend les blocs libres à la fin du thread.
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
                if first.is_null() { continue; }
                let mut last = first;
                unsafe {
                    while !(*(last as *mut *mut u8)).is_null() { last = *(last as *mut *mut u8); }
                    *(last as *mut *mut u8) = *all;
                }
                *all = first;
            }
        });
    }
}

/// Ce processus partage la mémoire d'une base.
pub fn separated() -> bool { START.load(Relaxed) != 0 }
/// À appeler dans une session neuve, qui n'a qu'un thread.
pub fn separate() {
    let p = unsafe { libc::mmap(null_mut(), ZONE, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0) };
    // Sans zone, tout marche quand même, en partageant moins.
    if p == libc::MAP_FAILED { return; }
    NEXT.store(p as usize, Relaxed);
    START.store(p as usize, Relaxed);
}

/// Rend au système les morceaux de zone entièrement libres, et ce que `malloc` peut rendre. Les autres threads peuvent
/// allouer : les blocs qu'ils ont en réserve comptent comme occupés.
pub fn trim() {
    let start = START.load(Relaxed);
    if start == 0 { return; }
    let used = (NEXT.load(Relaxed) - start) / CHUNK;
    // Hors de la zone, que l'on est en train de parcourir.
    let bytes = used.max(1) * 4;
    let free = unsafe { libc::mmap(null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) };
    if free == libc::MAP_FAILED { return; }
    let count = unsafe { std::slice::from_raw_parts_mut(free as *mut u32, used) };
    LOCAL.with(|l| {
        let l = unsafe { &mut *l.get() };
        let mut left = LEFT.lock().unwrap_or_else(|e| e.into_inner());
        let chunk = |p: *mut u8| (p as usize - start) / CHUNK;
        for c in 0..CLASSES { for mut p in [l.free[c], left.0[c]] { while !p.is_null() { count[chunk(p)] += size_of(c) as u32; p = unsafe { *(p as *mut *mut u8) }; } } }
        // Tout ce que le morceau a donné est revenu. Zéro : il sert encore à de nouvelles allocations.
        for (i, n) in count.iter_mut().enumerate() { let given = unsafe { *((start + i * CHUNK) as *const u32) }; *n = (*n != 0 && *n == given) as u32; }
        for c in 0..CLASSES {
            for list in [&mut l.free[c], &mut left.0[c]] {
                let mut p = std::mem::replace(list, null_mut());
                let mut last: *mut *mut u8 = list;
                while !p.is_null() {
                    unsafe {
                        let next = *(p as *mut *mut u8);
                        if count[chunk(p)] == 0 { *last = p; last = p as *mut *mut u8; *last = null_mut(); }
                        p = next;
                    }
                }
            }
        }
        for (i, n) in count.iter().enumerate() { if *n != 0 { unsafe { libc::madvise((start + i * CHUNK) as *mut _, CHUNK, libc::MADV_DONTNEED); } } }
    });
    unsafe { libc::munmap(free, bytes); libc::malloc_trim(0); }
}
/// Taille des blocs d'une classe.
fn size_of(c: usize) -> usize { if c < 64 { (c + 1) * 16 } else { let (d, k) = ((c - 64) / 4, (c - 64) % 4); (1024 << d) + (k + 1) * (256 << d) } }
/// Un morceau est plein : note ce qu'il a donné, dans son en-tête.
fn retire(l: &Local) { if l.end != 0 { unsafe { *((l.end - CHUNK) as *mut u32) = (l.at - (l.end - CHUNK) - HEAD) as u32; } } }

/// Classe d'une taille, et taille des blocs de cette classe : de 16 en 16 jusqu'à 1 Ko, puis quatre par doublement.
fn class(n: usize) -> (usize, usize) {
    if n <= 1024 { let c = n.div_ceil(16).max(1); return (c - 1, c * 16); }
    let top = (n - 1).ilog2() as usize;
    let step = 1 << (top - 2);
    let k = (n - 1 - (1 << top)) / step;
    (64 + (top - 10) * 4 + k, (1 << top) + (k + 1) * step)
}
fn small(l: &Layout) -> bool { l.size() <= SMALL && l.align() <= 16 }
fn mine(p: *mut u8, start: usize) -> bool { (p as usize).wrapping_sub(start) < ZONE }

#[cold]
fn refill(l: &mut Local, c: usize, size: usize) -> *mut u8 {
    // Enregistre `Leave` ; refusé si le thread se termine déjà.
    if !LAST.replace(true) { let _ = LEAVE.try_with(|_| ()); }
    if let Ok(mut left) = LEFT.try_lock() && !left.0[c].is_null() {
        let p = std::mem::replace(&mut left.0[c], null_mut());
        l.free[c] = unsafe { *(p as *mut *mut u8) };
        return p;
    }
    if l.at + size > l.end {
        let p = NEXT.fetch_add(CHUNK, Relaxed);
        if p + CHUNK > START.load(Relaxed) + ZONE { return null_mut(); }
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
        if START.load(Relaxed) == 0 || !small(&l) { return unsafe { System.alloc(l) }; }
        let (c, size) = class(l.size());
        LOCAL.with(|t| unsafe {
            let t = &mut *t.get();
            let p = t.free[c];
            if p.is_null() { return refill(t, c, size); }
            t.free[c] = *(p as *mut *mut u8);
            p
        })
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let start = START.load(Relaxed);
        if start == 0 || !small(&l) { return unsafe { System.dealloc(p, l) }; }
        if !mine(p, start) { return; }
        LOCAL.with(|t| unsafe { let t = &mut *t.get(); let c = class(l.size()).0; *(p as *mut *mut u8) = t.free[c]; t.free[c] = p; });
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if START.load(Relaxed) == 0 || !small(&l) { return unsafe { System.alloc_zeroed(l) }; }
        unsafe { let p = self.alloc(l); if !p.is_null() { p.write_bytes(0, l.size()); } p }
    }
    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        unsafe {
            let new = Layout::from_size_align_unchecked(n, l.align());
            if START.load(Relaxed) == 0 || !small(&l) && !small(&new) { return System.realloc(p, l, n); }
            if small(&l) && small(&new) && class(l.size()).0 == class(n).0 && mine(p, START.load(Relaxed)) { return p; }
            let q = self.alloc(new);
            if !q.is_null() { std::ptr::copy_nonoverlapping(p, q, l.size().min(n)); self.dealloc(p, l); }
            q
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn classes() {
        let mut last = (0, 16);
        for n in 1..=SMALL {
            let (c, size) = class(n);
            assert!(size >= n && size.is_multiple_of(16) && c < CLASSES && (n <= 64 || size <= n + n / 4 + 16), "{n} : {c} {size}");
            assert_eq!(size_of(c), size);
            assert!((c, size) == last || c == last.0 + 1 && size > last.1, "{n}");
            last = (c, size);
        }
        assert_eq!(last, (CLASSES - 1, SMALL));
    }
    /// Blocs d'avant et d'après, à plusieurs threads, dans un processus à part.
    #[test]
    fn session() {
        let old: Vec<Vec<u8>> = (0..2000).map(|i| vec![i as u8; i * 7 % 40000 + 1]).collect();
        let pid = unsafe { libc::fork() };
        if pid == 0 {
            separate();
            let ok = std::panic::catch_unwind(|| {
                let check = |v: &[Vec<u8>]| v.iter().enumerate().all(|(i, b)| b.len() == i * 7 % 40000 + 1 && b.iter().all(|x| *x == i as u8));
                assert!(check(&old));
                for _ in 0..3 {
                    std::thread::scope(|s| for _ in 0..4 { s.spawn(|| {
                        let mut v = old.clone();
                        for b in &mut v { let (n, x) = (b.len(), b[0]); b.resize(n + 5000, x); b.shrink_to(0); b.truncate(n); b.shrink_to_fit(); }
                        assert!(check(&v));
                        assert!(vec![0u8; 777].iter().all(|x| *x == 0));
                    }); });
                }
                // Des blocs vivants au milieu de beaucoup de blocs rendus.
                let mut v: Vec<Vec<u8>> = (0..20000).map(|i| vec![i as u8; i % 3000 + 1]).collect();
                let mut i = 0;
                v.retain(|_| { i += 1; i % 997 == 0 || i > 19000 });
                let before = v.clone();
                for _ in 0..3 {
                    trim();
                    assert!(v == before && check(&old));
                    let more: Vec<Vec<u8>> = (0..5000).map(|i| vec![!0; i % 3000 + 1]).collect();
                    assert!(v == before && more.iter().all(|b| b.iter().all(|x| *x == !0)));
                }
                drop(old);
            }).is_ok();
            unsafe { libc::_exit(!ok as i32) }
        }
        let mut st = 0;
        unsafe { libc::waitpid(pid, &mut st, 0); }
        assert_eq!(st, 0);
    }
}
