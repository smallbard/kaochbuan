# ADR 0002 : un service central et des sessions créées par `fork`

- **Statut :** proposé. Étape 1 (faisabilité) faite, étape 2 (cache commun) en partie.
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
3. **La session s'adapte à son projet après le `fork`**, de l'une de ces deux façons :
   - *comme modification* : le worktree est présenté comme une nouvelle version de celui de la base. Les fichiers gardent
     leur identité et seules les différences sont rechargées ;
   - *par changement de graphe* : les crates communes sont gardées, les autres sont chargées.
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

## Points à traiter

- **Threads.** `fork` ne garde que le thread appelant. La file du JIT, les threads qui détruisent les arbres de
  rust-analyzer, rayon et le serveur de macros sont à recréer dans la session. Sans cela, le JIT n'avance plus et la
  mémoire à libérer s'accumule.
- **Chemins.** *Comme modification*, les fichiers portent le nom de ceux de la base. `CARGO_MANIFEST_DIR`, les messages
  de panic et surtout `include_str!` et `include_bytes!` doivent suivre le vrai worktree, sans quoi le programme lirait
  les fichiers d'un autre.
- **État du C.** Une bibliothèque C chargée dans la base garderait son état : elle ne doit l'être que dans la session.
- **Terminal.** Le client transmet ses descripteurs, son dossier, son environnement et les signaux.
- **Cargo.** Le dossier commun est verrouillé pendant une construction : une première compilation fait attendre les autres.
- **Place disque.** Rien ne vide encore le cache commun.

## Étapes

1. **Faisabilité** : faite, voir ci-dessus. Le chargeur `project::Front` et `Machine::switch` en sont issus.
2. **Cache disque commun** : fait pour les scripts de construction, les macros et les bibliothèques C. Restent les ponts
   de `--natif` et le nettoyage.
3. **Service et sessions** : socket, client, base par projet, *changement de graphe* d'abord, puis *comme modification*.
4. **Préparation des bases** par la liste des fonctions utilisées, libération des bases inactives, `cargo check` à tour de
   rôle entre worktrees.
5. **API** pour les éditeurs et les agents : lancer, arrêter, lister, lire les erreurs, suivre les rechargements.

À la fin de l'étape 3, mesurer cinq worktrees d'projet-backend. Si le gain sur la mémoire ne dépasse pas nettement celui du
ménage seul, l'intérêt du service se réduit au temps de démarrage, et la suite est à rediscuter.
