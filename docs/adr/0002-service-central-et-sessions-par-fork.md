# ADR 0002 : un service central et des sessions créées par `fork`

- **Statut :** accepté, à l'essai derrière `--service`. Étapes 1 et 3 faites, étapes 2 et 4 en partie.
- **Date :** 2026-12-24

## Contexte

Usage visé : 2 ou 3 projets ouverts en même temps, avec 4 ou 5 worktrees pour les plus gros, soit 8 à 15 programmes.
Aujourd'hui, chacun demande un processus kaochbuan complet, qui recharge et réanalyse `std` et les dépendances.
Un « hello world » occupe environ 550 Mo, ripgrep 1 060 Mo.

Ce que partagent vraiment les projets, relevé sur projet-backend et ses voisins :

- **Entre worktrees d'un projet :** quatre `Cargo.lock` différents pour cinq worktrees d'projet-backend, mais toutes les
  dépendances externes des autres worktrees (833 à 847) figurent dans `main`.
- **Écart des sources :** un worktree est identique à `main`, trois ont 400 à 560 commits de retard et environ mille
  fichiers différents.
- **Entre projets :** 27 à 89 % des paquets du plus petit ont la même version dans l'autre. Les features réduisent
  encore ce partage : après projet-backend, ripgrep ne retrouve que 29 crates sur 85, surtout celles de `std`.

## Décision

1. **Un service par utilisateur** garde en mémoire des *bases* : rust-analyzer, IL et code machine déjà prêts.
2. **Un processus par programme**, appelé *session*, créé par `fork` d'une base. La mémoire est partagée jusqu'à sa
   première modification, et le code machine reste valable car les adresses ne changent pas.
3. **La session s'adapte à son worktree après le `fork`.** Ses fichiers prennent l'identité de ceux de la base, et seules
   les différences sont rechargées :
   - *comme modification*, si les manifestes et la configuration de Cargo sont les mêmes ;
   - *par changement de graphe* sinon : Cargo est interrogé, et seules les crates touchées sont retraduites ;
   - *rechargé*, si un fichier lu par `include_str!` diffère : le projet garde alors ses propres noms de fichiers.
4. **La base n'exécute jamais le programme.** Elle se prépare en traduisant et en compilant les fonctions que les
   sessions précédentes ont utilisées.
5. **Un cache disque commun**, `~/.cache/kaochbuan`, sert à tous les projets.

```mermaid
flowchart TB
    CLI[kaochbuan run / watch, éditeur, agent] -->|socket Unix| S[Service]
    S --> B1[Base projet-backend]
    S --> B2[Base autre projet]
    B1 -->|fork| W1[Session worktree 1]
    B1 -->|fork| W2[Session worktree 2]
    B2 -->|fork| W3[Session]
    W1 -.->|fonctions utilisées| B1
    B1 & B2 --- D[(Cache disque commun)]
```

## Ce qui a été écarté

| Option | Raison |
|---|---|
| Une seule VM pour tous les programmes | Dossier courant, environnement, signaux, `exit` et état du C appartiennent au processus ; un segfault arrêterait tout |
| Un rust-analyzer pour tous et des exécuteurs légers | Partage plus, mais demande du code déplaçable entre processus, et une modification bloque les autres projets. À reprendre si `fork` ne suffit pas |
| Une base par `Cargo.lock` identique | Presque chaque worktree aurait la sienne |

## Résultats de l'étape 1

Mesures du 2026-12-24 sur ripgrep, machine chargée : les mémoires sont fiables, les durées sont des ordres de
grandeur. « Privé » est la mémoire que la session ne partage pas.

| Situation | Mémoire privée après lancement | Après 50 rechargements |
|---|---|---|
| Processus indépendant, avant cette étape | 1 060 Mo | non mesuré |
| Processus indépendant, après ménage | environ 730 Mo | non mesuré |
| Session sur le même worktree | 48 Mo | 265 Mo |
| Session *comme modification* (5 fichiers, 13 fonctions) | 270 Mo | 330 Mo |
| Session *par changement de graphe* | 526 Mo | 575 Mo |

- **Le partage s'érode par une marche, pas par une pente.** Le premier rechargement recopiait 220 Mo, car salsa
  oublie alors ses résultats en trop. Ce ménage fait dans la base avant le `fork` ramène ce coût à 75 Mo. La mémoire
  croît encore d'environ 90 Mo sur les 10 rechargements suivants, puis presque plus.
- **Le ménage profite aussi à `watch` seul** : un tiers de mémoire en moins, 5 s après le lancement.
- **`OUT_DIR` empêchait le partage** : chaque worktree avait le sien, donc 23 dépendances de plus semblaient
  différentes. Avec un dossier de construction commun, toutes les dépendances externes de ripgrep sont gardées.
- **Cinq worktrees de ripgrep** occuperaient environ 2,4 Go, contre 5,3 Go avant cette étape et 3,7 Go avec le seul
  ménage. C'est une estimation : une base de 710 Mo et cinq sessions de 330 Mo.
- **projet-backend se charge** : 951 crates, 445 Mo avant toute exécution. La première fois, 43 s, dont 39 s pour compiler
  ses scripts de construction et ses macros ; ensuite 21 s, mais sur une machine saturée. Son exécution n'a pas été
  mesurée.

## Résultats de l'étape 3

Mémoire privée d'une session après une exécution, mesurée le 2026-12-24. La base s'y ajoute une fois.

| | Sans service | Base | Même worktree | Worktree proche | Worktree en retard de 400 à 560 commits |
|---|---|---|---|---|---|
| ripgrep, mémoire | 730 Mo | 698 Mo | 159 à 184 Mo | 215 Mo | |
| ripgrep, prêt puis exécuté | environ 3 s | | 0,45 s | 0,6 s | |
| projet-backend (`projet-backend --help`), mémoire | 1 720 Mo | 1 712 Mo | 88 à 238 Mo | 235 Mo | 1 150 à 1 190 Mo |
| projet-backend, prêt puis exécuté | 17 s | | moins de 1 s | 6 s | 8 à 10 s |

Le binaire principal, `projet-backend --help`, s'exécute depuis que la VM accepte `async` (ADR 0003). Ses mesures sont plus bas.

Les cinq worktrees réels d'projet-backend, mesurés avec `projet-backend`, occupent 5,7 Go au lieu d'environ 8,6 Go. Cette seconde
valeur est estimée à partir d'un seul processus mesuré. Avec cinq worktrees proches de `main`, ce serait environ 2,7 Go.

Le point d'arrêt prévu est donc passé, nettement pour les worktrees proches, et d'un tiers seulement pour les anciens :
quand une dépendance commune y change d'options, rust-analyzer revérifie tout ce qui en découle.

Ce que ces mesures ont appris :

- **`malloc` détruit le partage.** Il remplit les trous de la mémoire de la base, et chaque petit bloc fait recopier une
  page. Une session a donc son propre allocateur (`crates/cli/src/memory.rs`), et ne rend jamais les blocs hérités.
- **Ne préparer que l'utile.** Tout ce qui est atteignable depuis `main` représente 188 000 fonctions et 4,5 Go sur
  projet-backend. Les sessions notent donc les fonctions utilisées, et la base ne traduit que celles-là.
- **La base répète un rechargement** avant le premier `fork`, pour que ses tables soient déjà remplies.
- **Une dépendance est déclarée stable** à rust-analyzer. Sinon, tout changement de graphe la fait revérifier.

## Premier lancement en parallèle

Mesuré le 2026-12-25 avec `projet-backend --help`, 16 cœurs. « Avant » : `main` au commit `4acc132`.

| | Avant | Après |
|---|---|---|
| Sans service | 35,8 s | 12,8 s |
| Premier lancement avec service | non mesuré au calme | 15 s |
| Lancements suivants, même worktree | 1 s | 1,1 s |
| Worktree à 5 commits | 16 s | 8 à 11 s |
| Worktree en retard de plusieurs centaines de commits | 26 à 28 s | 9 à 12 s |

- **Les deux tiers du temps** servaient à résoudre les noms de 812 crates, l'une après l'autre. `names::resolve` le fait à
  8 threads au plus, dans l'ordre des dépendances et la plus longue chaîne d'abord. Au-delà de 8, rien ne change : cette
  chaîne demande 7 s de calcul. Les `impl` de traits et la retouche des sources sont aussi traités en parallèle.
- **Un serveur de macros par thread** : chacun ne répond qu'à une demande à la fois. Une crate garde toujours le même, car
  une macro peut se souvenir de ses appels précédents. Huit serveurs occupent environ 120 Mo.
- **Une session résolvait deux fois** les crates locales : l'environnement des crates déplacées était corrigé après coup.
- **Mémoire.** Une session de ce binaire occupe 1,5 Go pour un worktree à 5 commits, et 2,7 Go pour un ancien ; la base,
  2,7 Go. Le nombre de threads n'y change presque rien : 1,4 Go avec un seul.

`KAO_THREADS` fixe le nombre de threads.

## Limites connues

- `--natif` et `--eco` ne sont pas acceptés avec `--service`.
- Le programme n'a pas de terminal de contrôle : il lit et écrit bien le terminal, mais ne peut pas ouvrir `/dev/tty`.
- Un worktree partage les sorties des scripts de construction de la base si leurs entrées sont identiques. Un script qui
  lit autre chose, comme le numéro du commit, donnera la valeur de la base.
- Le premier rechargement d'un programme lancé sans service demande environ 200 ms s'il vient avant le premier ménage,
  au moins 5 s après le lancement. Les suivants prennent de 20 à 40 ms sur ripgrep.

## Points d'attention

- **Threads.** `fork` ne garde que le thread appelant. La base n'en a donc aucun autre à ce moment. Le JIT et le serveur
  de macros sont relancés dans la session, et rust-analyzer est compilé sans ses threads de destruction
  (`.cargo/config.toml`).
- **Chemins.** Les fichiers portent le nom de ceux de la base. `project::real` rend le vrai chemin pour les positions,
  `CARGO_MANIFEST_DIR`, les fichiers inclus et les macros.
- **État du C.** Une bibliothèque C chargée dans la base garderait son état : elle ne doit l'être que dans la session.
- **Terminal.** Le client transmet ses descripteurs, son dossier, son environnement et les signaux.
- **Cargo.** Le dossier commun est verrouillé pendant une construction : une première compilation fait attendre les autres.
- **Place disque.** Rien ne vide encore le cache commun.

## Étapes

1. **Faisabilité** : faite, voir ci-dessus. Le chargeur `project::Front` et `Machine::switch` en sont issus.
2. **Cache disque commun** : fait pour les scripts de construction, les macros et les bibliothèques C. Restent les ponts
   de `--natif` et le nettoyage.
3. **Service et sessions** : fait. `run` et `watch` acceptent `--service` (ou `KAO_SERVICE=1`), `list` et `stop` pilotent
   le service. Une base sans programme s'arrête après 30 minutes.
4. **Préparation des bases** : la traduction et l'analyse en parallèle sont faites. Restent le code machine préparé
   d'avance et `cargo check` à tour de rôle.
5. **API** pour les éditeurs et les agents : lancer, arrêter, lister, lire les erreurs, suivre les rechargements.

Le service deviendra le mode par défaut quand il aura servi quelque temps sur de vrais projets.
