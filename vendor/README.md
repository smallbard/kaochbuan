# Copies corrigées de rust-analyzer

Crates de rust-analyzer 2026-12-21 (commit `93f4803`), sans leurs tests, branchées par `[patch]` dans `Cargo.toml`. À
reprendre à chaque changement de version ; `grep -rn "kaochbuan :" vendor` montre les corrections.

| Crate | Correction |
|---|---|
| `hir-def` | Le constructeur d'une structure tuple disparaissait quand elle et ses champs étaient réservés à deux modules différents (`pub(in super::super) struct S(pub(super) u8)`) |
| `hir-expand` | `include_bytes!` ne lisait pas le fichier, et `include_str!` rendait une chaîne vide pour tout fichier autre que Rust |

Si une version de rust-analyzer corrige un de ces points, supprimer la copie et sa ligne dans `[patch]`.
