# Copies corrigées de rust-analyzer

Crates de rust-analyzer 2026-12-21 (commit `93f4803`), sans leurs tests, branchées par `[patch]` dans `Cargo.toml`. À
reprendre à chaque changement de version ; `grep -rn "kaochbuan :" vendor` montre les corrections.

| Crate | Correction |
|---|---|
| `hir-def` | Le constructeur d'une structure tuple disparaissait quand elle et ses champs étaient réservés à deux modules différents (`pub(in super::super) struct S(pub(super) u8)`) |
| `hir-def` | Un type nommé par une macro 2.0 (`pub macro weak(…)`) n'était pas cherché dans le module qui la définit : `std::process::Command` ne se traduisait pas |
| `hir-expand` | `include_bytes!` ne lisait pas le fichier, et `include_str!` rendait une chaîne vide pour tout fichier autre que Rust |
| `hir-expand` | `println!`, `eprintln!` et `writeln!` perdaient le saut de ligne quand leur format était une chaîne brute ou une macro (`println!(concat!(…))`) |
| `hir-expand` | Ajouts pour le service (ADR 0002) : vrai chemin d'un fichier vu sous un autre nom, et table des macros réécrite seulement si elle change |
| `hir-def`, `hir-expand` | Pour le service aussi : un chemin absolu dans `#[path]` ou `include!` désigne le fichier du worktree de la session |
| `hir-ty` | Une variante écrite par un alias de type (`type A = Cow<str>; A::Borrowed("")`) faisait perdre les captures de la fermeture |
| `hir-ty` | Un type associé hérité de l'implémentation spécialisée (`Fuse<I>` pour `I: FusedIterator`) restait inconnu |
| `hir-ty` | Un paramètre générique constant passé comme argument (`_mm_slli_si128(a, 2)`) n'avait pas de valeur |
| `hir-ty` | Le type caché d'un alias `type T = impl …` défini par `#[define_opaque(T)]` restait inconnu : `Backtrace`, `env::split_paths` |

Si une version de rust-analyzer corrige un de ces points, supprimer la copie et sa ligne dans `[patch]`.
