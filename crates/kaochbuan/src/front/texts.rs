//! Texts of the libraries, on the disk. rust-analyzer keeps the text of every file, but reads that of a library again only
//! to analyze more of it.
//!
//! The texts go one after the other to an area of their own, whose pages then become those of a file without a name: the
//! system can take them back, and reads them again if needed. The pages are private: what a process writes there, such as
//! the counters of the `Arc`s, stays its own, and does not reach the sessions of the same base.
use std::{
    alloc::Layout,
    cell::Cell,
    fs::OpenOptions,
    io::Write,
    os::{fd::AsRawFd, unix::fs::OpenOptionsExt},
    ptr::null_mut,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
};

/// Reserved address space, with no memory behind it as long as it is not used.
const SIZE: usize = 16 << 30;
const PAGE: usize = 4096;

/// Start of the area; 0 as long as there is none.
static START: AtomicUsize = AtomicUsize::new(0);
/// First free byte, and end of what is on the disk.
static NEXT: AtomicUsize = AtomicUsize::new(0);
static SAVED: AtomicUsize = AtomicUsize::new(0);
/// Texts are being loaded: the allocator looks at `HERE` only in that case.
static LOADING: AtomicBool = AtomicBool::new(false);
thread_local! {
    /// What this thread allocates goes to the area.
    static HERE: Cell<bool> = const { Cell::new(false) };
}

/// For the allocator: a block of the area, if this is a text being loaded.
#[inline(always)]
pub fn alloc(l: &Layout) -> Option<*mut u8> {
    if LOADING.load(Relaxed) { take(l) } else { None }
}
/// For the allocator: this block is in the area, where nothing is ever freed.
#[inline(always)]
pub fn has(p: *mut u8) -> bool {
    let start = START.load(Relaxed);
    start != 0 && (p as usize).wrapping_sub(start) < SIZE
}
#[cold]
fn take(l: &Layout) -> Option<*mut u8> {
    if !HERE.try_with(|h| h.get()).unwrap_or(false) {
        return None;
    }
    // A single thread loads: see `Loading`.
    let p = NEXT.load(Relaxed).next_multiple_of(l.align());
    let end = p.checked_add(l.size())?;
    if end > START.load(Relaxed) + SIZE {
        return None;
    }
    NEXT.store(end, Relaxed);
    Some(p as *mut u8)
}

/// Loading of texts. When it ends, they go to the disk: nothing else may use them before.
pub struct Loading(bool);
impl Loading {
    pub fn start() -> Loading {
        if START.load(Relaxed) == 0 {
            let (prot, flags) = (libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS);
            let p = unsafe { libc::mmap(null_mut(), SIZE, prot, flags | libc::MAP_NORESERVE, -1, 0) };
            // Without the area, the texts stay with the rest.
            if p == libc::MAP_FAILED {
                return Loading(false);
            }
            NEXT.store(p as usize, Relaxed);
            SAVED.store(p as usize, Relaxed);
            START.store(p as usize, Relaxed);
        }
        // Another load is in progress: this one does without the area.
        Loading(!LOADING.swap(true, Relaxed))
    }
    /// Converts a text, usually to an `Arc<str>`, which is allocated in the area.
    pub fn text<T: for<'a> From<&'a str>>(&self, s: &str) -> T {
        HERE.set(self.0);
        let t = T::from(s);
        HERE.set(false);
        t
    }
}
impl Drop for Loading {
    fn drop(&mut self) {
        if !self.0 {
            return;
        }
        LOADING.store(false, Relaxed);
        let (from, to) = (SAVED.load(Relaxed), NEXT.load(Relaxed).next_multiple_of(PAGE));
        if from == to {
            return;
        }
        NEXT.store(to, Relaxed);
        SAVED.store(to, Relaxed);
        // On failure, a full disk for example, the texts stay in memory.
        let _ = unsafe { save(from, to - from) };
    }
}
/// Replaces these pages by those of a file that has the same contents.
unsafe fn save(at: usize, len: usize) -> std::io::Result<()> {
    let dir = crate::front::project::cache();
    std::fs::create_dir_all(&dir)?;
    let mut f = OpenOptions::new().read(true).write(true).custom_flags(libc::O_TMPFILE).mode(0o600).open(dir)?;
    f.write_all(unsafe { std::slice::from_raw_parts(at as *const u8, len) })?;
    let (prot, flags) = (libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_FIXED);
    let p = unsafe { libc::mmap(at as *mut _, len, prot, flags, f.as_raw_fd(), 0) };
    if p == libc::MAP_FAILED { Err(std::io::Error::last_os_error()) } else { Ok(()) }
}
/// Gives back to the system the pages already read. Those that were written are kept, unlike with `MADV_DONTNEED`.
pub fn release() {
    let (start, end) = (START.load(Relaxed), SAVED.load(Relaxed));
    if start != end {
        unsafe {
            libc::madvise(start as *mut _, end - start, libc::MADV_PAGEOUT);
        }
    }
}
