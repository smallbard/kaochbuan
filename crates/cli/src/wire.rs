//! Exchanges between clients, service and bases, over Unix sockets: a request is a sequence of fields, along with the
//! descriptors that the session must take over. The answers are lines of text.
use std::{io::{self, Read, Write}, os::{fd::{AsRawFd, FromRawFd, OwnedFd, RawFd}, unix::net::UnixStream}, time::{Duration, Instant}};

/// More than any real environment; protects from a client that would speak another language.
const MAX: usize = 64 << 20;
const FDS: usize = 8;

/// Sends the fields; the descriptors travel with the first bytes.
pub fn send(s: &UnixStream, fields: &[Vec<u8>], fds: &[RawFd]) -> io::Result<()> {
    assert!(fds.len() <= FDS);
    let mut b = vec![0; 8];
    for f in fields { b.extend((f.len() as u32).to_ne_bytes()); b.extend(f); }
    let n = (b.len() - 8) as u64;
    b[..8].copy_from_slice(&n.to_ne_bytes());
    let mut control = [0u64; 16];
    let sent = unsafe {
        let mut iov = libc::iovec { iov_base: b.as_mut_ptr() as *mut _, iov_len: b.len() };
        let mut m: libc::msghdr = std::mem::zeroed();
        (m.msg_iov, m.msg_iovlen) = (&mut iov, 1);
        if !fds.is_empty() {
            let size = size_of_val(fds) as u32;
            (m.msg_control, m.msg_controllen) = (control.as_mut_ptr() as *mut _, libc::CMSG_SPACE(size) as _);
            let c = libc::CMSG_FIRSTHDR(&m);
            ((*c).cmsg_level, (*c).cmsg_type, (*c).cmsg_len) = (libc::SOL_SOCKET, libc::SCM_RIGHTS, libc::CMSG_LEN(size) as _);
            std::ptr::copy_nonoverlapping(fds.as_ptr() as *const u8, libc::CMSG_DATA(c), size as usize);
        }
        libc::sendmsg(s.as_raw_fd(), &m, libc::MSG_NOSIGNAL)
    };
    if sent <= 0 { return Err(io::Error::last_os_error()); }
    let mut s = s;
    s.write_all(&b[sent as usize..])
}

/// Receives a request. `None`: the other side closed.
pub fn receive(s: &UnixStream) -> io::Result<Option<(Vec<Vec<u8>>, Vec<OwnedFd>)>> {
    let mut head = [0u8; 8];
    let mut control = [0u64; 16];
    let mut fds = vec![];
    let n = unsafe {
        let mut iov = libc::iovec { iov_base: head.as_mut_ptr() as *mut _, iov_len: head.len() };
        let mut m: libc::msghdr = std::mem::zeroed();
        (m.msg_iov, m.msg_iovlen, m.msg_control, m.msg_controllen) = (&mut iov, 1, control.as_mut_ptr() as *mut _, size_of_val(&control) as _);
        let n = libc::recvmsg(s.as_raw_fd(), &mut m, libc::MSG_CMSG_CLOEXEC);
        let mut c = libc::CMSG_FIRSTHDR(&m);
        while n > 0 && !c.is_null() {
            if (*c).cmsg_level == libc::SOL_SOCKET && (*c).cmsg_type == libc::SCM_RIGHTS {
                let count = ((*c).cmsg_len as usize - libc::CMSG_LEN(0) as usize) / 4;
                for i in 0..count { fds.push(OwnedFd::from_raw_fd((libc::CMSG_DATA(c) as *const RawFd).add(i).read_unaligned())); }
            }
            c = libc::CMSG_NXTHDR(&m, c);
        }
        n
    };
    if n < 0 { return Err(io::Error::last_os_error()); }
    if n == 0 { return Ok(None); }
    let mut s = s;
    s.read_exact(&mut head[n as usize..])?;
    let bad = || io::Error::new(io::ErrorKind::InvalidData, "malformed request");
    let len = usize::try_from(u64::from_ne_bytes(head)).ok().filter(|n| *n <= MAX).ok_or_else(bad)?;
    let mut b = vec![0; len];
    s.read_exact(&mut b)?;
    let (mut b, mut fields) = (&b[..], vec![]);
    while !b.is_empty() {
        let (n, rest) = b.split_first_chunk::<4>().ok_or_else(bad)?;
        let (f, rest) = rest.split_at_checked(u32::from_ne_bytes(*n) as usize).ok_or_else(bad)?;
        fields.push(f.to_vec());
        b = rest;
    }
    Ok(Some((fields, fds)))
}

/// One line of answer. The client may be gone.
pub fn say(s: &UnixStream, line: &str) { let mut s = s; let _ = s.write_all(format!("{}\n", line.replace('\n', "\u{1f}")).as_bytes()); }

/// Waits for one of these descriptors to be readable or closed. Empty: the delay ran out, and nothing else.
pub fn wait(fds: &[RawFd], delay: Option<Duration>) -> io::Result<Vec<RawFd>> {
    let end = delay.map(|d| Instant::now() + d);
    let mut p: Vec<libc::pollfd> = fds.iter().map(|f| libc::pollfd { fd: *f, events: libc::POLLIN, revents: 0 }).collect();
    loop {
        // Rounded up: a delay of less than a millisecond must not become a busy loop.
        let left = end.map_or(-1, |e| e.saturating_duration_since(Instant::now()).as_micros().div_ceil(1000).min(i32::MAX as u128) as i32);
        if unsafe { libc::poll(p.as_mut_ptr(), p.len() as _, left) } >= 0 { return Ok(p.iter().filter(|p| p.revents != 0).map(|p| p.fd).collect()); }
        let e = io::Error::last_os_error();
        if e.kind() != io::ErrorKind::Interrupted { return Err(e); }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    /// A signal is not the end of the delay: a base would believe that nobody uses it any more.
    #[test]
    fn a_signal_does_not_end_the_wait() {
        extern "C" fn nothing(_: i32) {}
        unsafe { let mut a: libc::sigaction = std::mem::zeroed(); a.sa_sigaction = nothing as *const () as usize; assert_eq!(libc::sigaction(libc::SIGUSR1, &a, std::ptr::null_mut()), 0); }
        let (a, b) = UnixStream::pair().unwrap();
        let waiting = unsafe { libc::pthread_self() } as usize;
        let t = std::thread::spawn(move || {
            for _ in 0..5 { std::thread::sleep(Duration::from_millis(10)); unsafe { libc::pthread_kill(waiting as libc::pthread_t, libc::SIGUSR1); } }
            say(&a, "ready");
            a
        });
        assert_eq!(wait(&[b.as_raw_fd()], Some(Duration::from_secs(30))).unwrap(), [b.as_raw_fd()]);
        let _a = t.join().unwrap();
        (&b).read_exact(&mut [0; 6]).unwrap();
        assert!(wait(&[b.as_raw_fd()], Some(Duration::from_millis(20))).unwrap().is_empty());
    }
    #[test]
    fn fields_and_descriptors() {
        let (a, b) = UnixStream::pair().unwrap();
        let (mut out, inn) = UnixStream::pair().unwrap();
        let big = vec![7u8; 3 << 20];
        let fields = vec![b"run".to_vec(), vec![], big];
        let t = std::thread::spawn({ let f = fields.clone(); move || { send(&a, &f, &[inn.as_raw_fd()]).unwrap(); send(&a, &[], &[]).unwrap(); } });
        let (got, mut fds) = receive(&b).unwrap().unwrap();
        assert!(got == fields && fds.len() == 1);
        assert!(receive(&b).unwrap().unwrap().0.is_empty());
        t.join().unwrap();
        assert!(receive(&b).unwrap().is_none());
        out.write_all(b"ok").unwrap();
        let mut r = [0; 2];
        UnixStream::from(fds.remove(0)).read_exact(&mut r).unwrap();
        assert_eq!(&r, b"ok");
    }
}
