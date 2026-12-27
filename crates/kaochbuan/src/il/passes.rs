//! Tests on a small loaded project: conditional drops, `async` bodies cut in two, touch-ups of the sources.
use hir_def::{DefWithBodyId, FunctionId, ModuleDefId, nameres::crate_def_map};

use hir_ty::next_solver::GenericArgs;

use crate::{
    Machine,
    front::project,
    il::{coroutine, ty::name, *},
    runtime::machine::Key,
};

const MAIN: &str = r#"
async fn stop() {}
async fn first_then_second(n: u8) -> usize {
    let a = { let first = [n; 100]; stop().await; first[1] as usize };
    let b = { let second = [n; 100]; stop().await; second[2] as usize };
    a + b
}
async fn both(n: u8) -> usize { let first = [n; 100]; let second = [n; 100]; stop().await; first[1] as usize + second[2] as usize }
async fn finished(n: u8) -> usize { let first = [n; 100]; let x = first[1] as usize; stop().await; x }
async fn borrowed(n: u8) -> usize { let first = [n; 100]; let x = first.len(); stop().await; x }
fn always() { let _s = String::new(); }
fn never() { let s = String::new(); drop(s); }
fn sometimes(c: bool) { let s = String::new(); if c { drop(s); } }
fn main() {}
"#;

struct Project {
    front: project::Front,
    krate: base_db::Crate,
    main: vfs::FileId,
    dir: std::path::PathBuf,
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
fn load() -> Project {
    let dir = std::env::temp_dir().join(format!("kaochbuan-passes-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"passes\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/main.rs"), MAIN).unwrap();
    let front = project::load(&dir).unwrap();
    let main = front
        .vfs
        .iter()
        .find(|(_, p)| p.to_string().ends_with("src/main.rs") && p.to_string().contains("kaochbuan-passes-"))
        .unwrap()
        .0;
    let krate = *front.crates_of(&[main]).iter().next().unwrap();
    Project { front, krate, main, dir }
}

/// A single project for everything: loading it takes longer than all the rest.
#[test]
fn passes() {
    let p = load();
    fix(&p);
    let m = Machine::new(&p.front.db, p.krate);
    m.locked(|| {
        drops(&m, p.krate);
        futures(&m, p.krate);
        kept_il(&m, p.krate);
    });
}

/// Once translated, a function of a library no longer needs its IL, unlike one of the workspace.
fn kept_il(m: &Machine<'_>, krate: base_db::Crate) {
    let path = ["panicking", "panic_const", "panic_const_add_overflow"];
    let foreign = crate::front::find::function(m.cx.db, base_db::LangCrateOrigin::Core, &path).unwrap();
    for (f, kept) in [(function(m, krate, "always"), true), (foreign, false)] {
        let k = Key::Item(DefWithBodyId::FunctionId(f).into());
        m.code(m.slot(Inst::Fn(f, GenericArgs::empty()))).map(|_| ()).unwrap();
        assert_eq!(m.bodies.borrow().contains_key(&k), kept);
        assert!(m.body(k).is_ok());
    }
}
fn function(m: &Machine<'_>, krate: base_db::Crate, n: &str) -> FunctionId {
    let map = crate_def_map(m.cx.db, krate);
    match map[map.root].scope.get(&name(n)).take_values() {
        Some(ModuleDefId::FunctionId(f)) => f,
        o => panic!("{n}: {o:?}"),
    }
}
fn body<'db>(m: &Machine<'db>, krate: base_db::Crate, n: &str) -> Body<'db> {
    (*m.body(Key::Item(DefWithBodyId::FunctionId(function(m, krate, n)).into()))).clone().unwrap()
}

fn drops(m: &Machine<'_>, krate: base_db::Crate) {
    for (n, dropped, flag) in [("always", true, false), ("never", false, false), ("sometimes", true, true)] {
        let b = body(m, krate, n);
        // On the normal path: the unwind of a call can always meet a value to drop.
        let (mut seen, mut todo) = (std::collections::HashSet::new(), vec![0]);
        let (mut drops, mut tests) = (0, 0);
        while let Some(i) = todo.pop() {
            if !seen.insert(i) {
                continue;
            }
            match &b.blocks[i as usize].term {
                Term::Drop { target, .. } => {
                    drops += 1;
                    todo.push(*target);
                }
                Term::Call { target, .. } => todo.push(*target),
                t => {
                    if let Term::Switch { op: Operand::Copy(p), .. } = t
                        && p.local as usize > b.args
                    {
                        tests += 1;
                    }
                    todo.extend(t.succ());
                }
            }
        }
        assert_eq!((drops > 0, tests > 0), (dropped, flag), "{n}: {b:?}");
    }
}

fn futures(m: &Machine<'_>, krate: base_db::Crate) {
    let size = |n: &str, stops: usize| {
        let b = body(m, krate, n);
        let t = b
            .locals
            .iter()
            .map(|t| m.cx.norm(*t))
            .find(|t| coroutine::of(*t).is_some())
            .unwrap_or_else(|| panic!("no future: {b:?}"));
        let (id, by_move, _) = coroutine::of(t).unwrap();
        let c = m.cx.coroutine(id, by_move).unwrap();
        for (b, others) in [(&c.poll, 3), (&c.drop, 1)] {
            assert!(!b.blocks.iter().any(|b| matches!(b.term, Term::Yield { .. })), "{n}");
            // One entry per suspension, plus the states that every future has.
            assert!(
                matches!(&b.blocks[0].term, Term::Switch { cases, .. } if cases.len() == others + stops),
                "{n}: {:?}",
                b.blocks[0].term
            );
        }
        let l = m.cx.layout(t).unwrap();
        let place: Vec<(u64, u64)> =
            m.cx.future(t)
                .unwrap()
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    let o = l.fields.offset(i).bytes();
                    (o, o + m.cx.layout(*t).unwrap().size.bytes())
                })
                .collect();
        for (i, a) in place.iter().enumerate() {
            assert!(a.1 <= l.size.bytes(), "{n}: field {i} outside the future");
            for (j, b) in place.iter().enumerate().skip(i + 1) {
                if c.clash(i, j) || i == coroutine::STATE as usize {
                    assert!(
                        a.1 <= b.0 || b.1 <= a.0 || a.0 == a.1 || b.0 == b.1,
                        "{n}: fields {i} and {j}, useful together, share {a:?} and {b:?}"
                    );
                }
            }
        }
        l.size.bytes()
    };
    // Two arrays never alive together share their place; the others do not.
    assert!((100..200).contains(&size("first_then_second", 2)), "{}", size("first_then_second", 2));
    assert!((200..300).contains(&size("both", 1)), "{}", size("both", 1));
    // Not read again: not saved. Borrowed: somebody can still read it.
    assert!(size("finished", 1) < 100, "{}", size("finished", 1));
    assert!((100..200).contains(&size("borrowed", 1)), "{}", size("borrowed", 1));
}

fn fix(p: &Project) {
    let fix = |t: &str| project::fix(&p.front.db, p.main, t);
    // `absent` is not a known option: inactive.
    // Between `<` and `>`: what must be erased.
    for t in [
        "vec![<#[cfg(absent)] 1,> 2]",
        "vec![1, <#[cfg(absent)] 2>]",
        "vec![1, <#[cfg(not(absent))]> 2]",
        "vec![<#[cfg(not(absent))]>< #[cfg(absent)] f(1, 2),> 3]",
        "vec![<#[cfg(absent)]\n    1,>\n    2]",
        "vec![vec![<#[cfg(absent)] 1,> 2]]",
        "std::vec![vec![<#[cfg(absent)] vec![#[cfg(absent)] 1],> vec![2]]]",
    ] {
        let mut erased = false;
        let after: String = t
            .chars()
            .filter_map(|c| match c {
                '<' => {
                    erased = true;
                    None
                }
                '>' => {
                    erased = false;
                    None
                }
                '\n' => Some(c),
                _ => Some(if erased { ' ' } else { c }),
            })
            .collect();
        let before = t.replace(['<', '>'], "");
        assert_eq!(fix(&format!("fn f() {{ {before}; }}")), Some(format!("fn f() {{ {after}; }}")), "{before}");
    }
    // Nothing to erase: the text is left alone.
    for t in [
        "fn f() { vec![1, 2]; }",
        "#[cfg(absent)] fn f() { vec![1]; }",
        "fn f() { other![#[cfg(absent)] 1]; vec![2]; }",
    ] {
        assert_eq!(fix(t), None, "{t}");
    }
}
