//! Résultats natifs de référence : « nom panic » ou « nom v0 v1 ... ».
fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    for (name, f) in conformance::ALL {
        match std::panic::catch_unwind(f) {
            Ok(o) => println!("{name} {}", o.map(|x| x.to_string()).join(" ")),
            Err(_) => println!("{name} panic"),
        }
    }
}
