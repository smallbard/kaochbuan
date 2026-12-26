//! Diagnostic. `KAO_TRACE=1` écrit chaque appel ; `KAO_TRACE=fin` garde les derniers et la pile de chaque thread, et ne
//! les écrit que si la mémoire faute.
use std::{cell::RefCell, collections::VecDeque, sync::Once};

/// Nom d'une fonction traduite, gardée aussi longtemps que la machine.
type Name = *const str;

thread_local! { static CALLS: RefCell<(VecDeque<(usize, Name)>, Vec<Name>)> = const { RefCell::new((VecDeque::new(), vec![])) }; }

extern "C" fn fault(s: i32) {
    // Le processus est perdu de toute façon : écrire sans précaution ne peut plus rien casser.
    let _ = CALLS.try_with(|c| if let Ok(c) = c.try_borrow() {
        eprintln!("faute mémoire (signal {s}). Derniers appels :");
        for (d, n) in &c.0 { eprintln!("{d:5} {}", unsafe { &**n }); }
        eprintln!("pile : {}", c.1.iter().rev().take(60).map(|n| unsafe { &**n }).collect::<Vec<_>>().join(" < "));
    });
    unsafe { libc::signal(s, libc::SIG_DFL); libc::raise(s); }
}

#[cold]
pub fn call(depth: usize, name: &str) {
    static ONCE: Once = Once::new();
    static mut END: bool = false;
    ONCE.call_once(|| if std::env::var("KAO_TRACE").as_deref() == Ok("fin") {
        unsafe { END = true; for s in [libc::SIGSEGV, libc::SIGBUS] { libc::signal(s, fault as *const () as usize); } }
    });
    if unsafe { !END } { eprintln!("{}{name}", " ".repeat(depth)); return; }
    CALLS.with_borrow_mut(|c| {
        if c.0.len() == 40 { c.0.pop_front(); }
        c.0.push_back((depth, name));
        c.1.resize(depth, "");
        c.1.push(name);
    });
}
