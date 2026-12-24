//! Échanges entre clients, service et bases, par sockets Unix : une demande est une suite de champs, accompagnée des
//! descripteurs que la session doit reprendre. Les réponses sont des lignes de texte.
use std::{io::{self, Read, Write}, os::{fd::{AsRawFd, FromRawFd, OwnedFd, RawFd}, unix::net::UnixStream}};

/// Plus qu'aucun environnement réel ; protège d'un client qui parlerait un autre langage.
const MAX: usize = 64 << 20;
const FDS: usize = 8;

/// Envoie les champs ; les descripteurs voyagent avec les premiers octets.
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

/// Reçoit une demande. `None` : l'autre côté a fermé.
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
    let bad = || io::Error::new(io::ErrorKind::InvalidData, "demande mal formée");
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

/// Une ligne de réponse. Le client a pu partir.
pub fn say(s: &UnixStream, line: &str) { let mut s = s; let _ = s.write_all(format!("{}\n", line.replace('\n', "\u{1f}")).as_bytes()); }

/// Attend qu'un de ces descripteurs soit lisible ou fermé. Vide : délai écoulé.
pub fn wait(fds: &[RawFd], delay: Option<std::time::Duration>) -> Vec<RawFd> {
    let mut p: Vec<libc::pollfd> = fds.iter().map(|f| libc::pollfd { fd: *f, events: libc::POLLIN, revents: 0 }).collect();
    let n = unsafe { libc::poll(p.as_mut_ptr(), p.len() as _, delay.map_or(-1, |d| d.as_millis().min(i32::MAX as u128) as i32)) };
    if n <= 0 { return vec![]; }
    p.iter().filter(|p| p.revents != 0).map(|p| p.fd).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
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
