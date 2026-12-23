//! Résultats natifs de référence : « nom panic » ou « nom v0 v1 ... ».
//! Avec `speed` : « nom résultat ns », temps CPU minimal d'un appel.
fn main() {
    if std::env::args().nth(1).as_deref() == Some("speed") { return speed(); }
    std::panic::set_hook(Box::new(|_| ()));
    for (name, f) in conformance::ALL {
        match std::panic::catch_unwind(f) {
            Ok(o) => println!("{name} {}", o.map(|x| x.to_string()).join(" ")),
            Err(_) => println!("{name} panic"),
        }
    }
}

fn speed() {
    for (name, f) in conformance::speed::ALL {
        // Assez d'appels par mesure pour que l'horloge soit précise.
        let time = |n: u32| { let t = cpu(); for _ in 0..n { std::hint::black_box(f()); } cpu() - t };
        let mut n = 1;
        while time(n) < 500_000 { n *= 2; }
        let best = (0..60).map(|_| time(n)).min().unwrap() as f64 / n as f64;
        println!("{name} {} {best}", f());
    }
}

/// Temps CPU du thread en ns : insensible aux autres programmes, sauf par le cache et la fréquence.
fn cpu() -> u64 {
    #[repr(C)]
    struct Ts { s: i64, n: i64 }
    unsafe extern "C" { fn clock_gettime(id: i32, t: *mut Ts) -> i32; }
    let mut t = Ts { s: 0, n: 0 };
    assert_eq!(unsafe { clock_gettime(3, &mut t) }, 0);
    (t.s * 1_000_000_000 + t.n) as u64
}
