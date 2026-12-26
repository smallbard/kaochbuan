<img src="assets/logo.svg" alt="Logo de kaochbuan : un goéland en vol rapide, qui traîne un crabe dans ses pattes" width="160">

# kaochbuan

Machine virtuelle de développement pour Rust : exécuter un projet sans le compiler, et recharger son code à
chaud à chaque enregistrement. Sur ripgrep, un corps de fonction modifié est actif en 20 à 38 ms.

État : prototype, Linux x86-64 seulement.

    cargo build --release
    target/release/kaochbuan run   [--bin <nom>] [<projet>] [-- <arguments>]
    target/release/kaochbuan watch [--bin <nom>] [<projet>] [-- <arguments>]
    target/release/kaochbuan list | stop

Avec `--service`, `run` et `watch` passent par un service commun, qui garde les projets en mémoire et les partage entre
leurs worktrees ([ADR 0002](docs/adr/0002-service-central-et-sessions-par-fork.md)). Il démarre tout seul.

`run` et `watch` rendent au système la mémoire du chargement quelques secondes après le lancement.
`watch` recharge les fonctions modifiées pendant que le programme tourne, ou relance `main` s'il est terminé.
Le code C compilé par les `build.rs` des dépendances est chargé à la demande (il faut une commande `cc`).

| Option | Effet |
|---|---|
| `--no-check` | Ne lance pas `cargo check` en arrière-plan : le code que rustc refuserait n'est plus signalé |
| `--natif a,b` | Exécute en code optimisé les fonctions chaudes de ces dépendances ; `a!` accepte aussi celles qui ont un état global |
| `--eco` | Limite la mémoire pendant le lancement, qui devient plus long |
| `--quiet` | Masque les messages de chargement |

- [`docs/adr/`](docs/adr/) : décisions d'architecture
- Cache commun à tous les projets : `~/.cache/kaochbuan`, ou le dossier donné par `KAO_CACHE`
- [`bench/`](bench/) : mesures de vitesse et test d'exactitude
