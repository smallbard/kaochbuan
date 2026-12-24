# ADR 0001 : un IL dédié, produit à partir de rust-analyzer

- **Statut :** accepté
- **Date :** 2026-12-23

## Contexte

kaochbuan veut réduire l'attente entre une modification de code Rust et son exécution. Objectif : moins de
100 ms entre l'enregistrement d'un fichier et le remplacement de la fonction dans le programme en cours,
sur un projet de la taille de ripgrep.

Passer par rustc impose au minimum le coût de `cargo check`. Nous avons donc mesuré ce que donne
rust-analyzer gardé en mémoire (temps réels médians sur ripgrep, machine au repos).

| Modification | MIR de la fonction | MIR du workspace | `cargo check` | `cargo build` |
|---|---|---|---|---|
| Corps, crate `rg` | 12 ms | 34 ms | 224 ms | 465 ms |
| Corps, crate `searcher` | 10 ms | 33 ms | 401 ms | 677 ms |
| Nouvelle fonction `pub`, crate `searcher` | 8 ms | 33 ms | 398 ms | 672 ms |

Ces temps ne comptent ni la génération de l'IL, ni le remplacement à chaud.

Nous avons aussi exécuté 103 cas en natif puis via le MIR de rust-analyzer : 55 identiques, 23 faux, 25 échecs.

- **Types et layouts :** aucun mauvais choix de méthode repéré dans les cas qui aboutissent ; les 5 cas de
  layout sont identiques.
- **Génération du MIR :** elle cause 10 des 23 résultats faux. Drop oublié lors d'une affectation, mauvaise
  adresse avec un `Deref` surchargé, ordre inversé dans `a[i] += e`, temporaires détruits trop tard.
- **Interpréteur de rust-analyzer :** il en cause 7. Les 6 derniers ne sont pas expliqués.

## Décision

1. **rust-analyzer sert de frontend** : parsing, macros, types et traits. Son MIR n'est pas utilisé, et
   nous calculons nous-mêmes les layouts composés (voir « Résultats de l'étape 1 »).
2. **Nous écrivons notre propre traduction** de sa représentation typée vers un IL dédié.
3. **L'IL est explicite** : drops, bornes, débordements et nettoyage après panic y figurent. L'interpréteur
   ne décide de rien.
4. **Exécution mixte** : tout peut être interprété, y compris `std` et les dépendances. Les dépendances choisies
   par l'utilisateur s'exécutent en natif, dans la même mémoire et avec les mêmes layouts (révisé après
   l'étape 3, voir « Résultats des étapes 2 à 5 »).
5. **`cargo check` tourne en arrière-plan** et reste l'arbitre : borrow checker, erreurs que rust-analyzer ne
   voit pas, écarts entre rustc et la VM. Il ne bloque pas l'exécution.
   - **Déclenchement :** après une courte pause sans modification, jamais à chaque frappe. Une nouvelle
     modification annule le passage en cours.
   - **Désactivation :** possible par configuration, par exemple quand l'éditeur lance déjà `cargo check`. La VM
     ne signale alors plus le code invalide que rust-analyzer laisse passer.

```mermaid
flowchart LR
    F[Fichier modifié] --> RA[rust-analyzer résident]
    F --> CC[cargo check en arrière-plan]
    RA --> T[Traduction vers l'IL]
    T --> IL[IL générique en cache]
    IL -->|remplacement à chaud| TF
    subgraph P[Programme en cours]
        TF[Table des fonctions] --> I[Interpréteur, puis JIT]
        I <-->|ponts| N[Dépendances et std natives]
    end
```

### Forme de l'IL

Typé, à registres, en blocs de base. Chaque variable locale a une place fixe dans la frame, en mémoire
native, donc son adresse peut être passée à du code compilé. Deux niveaux :

- **IL générique** : une fonction Rust = une fonction d'IL, avec ses paramètres de type. Unité de cache et de
  rechargement, identifiée par son hash.
- **IL instancié** : types concrets, offsets et appels résolus. Produit au premier appel, seul exécuté.

| Famille | Instructions | Règle |
|---|---|---|
| Données | `move`, `copy`, `const`, `cast` | `move` rend la source inutilisable |
| Mémoire | `ref`, `ref mut`, `addr`, `load`, `store` | `store` ne détruit jamais l'ancienne valeur |
| Calcul | `add`, `lt`, `add.checked`… | Le débordement est un résultat explicite |
| Agrégats | `make`, `field`, `discr`, `len` | Offsets résolus à l'instanciation |
| Durée de vie | `drop`, `flag.set`, `flag.clear` | Aucun drop ailleurs |
| Contrôle | `goto`, `switch`, `assert`, `ret`, `resume` | `assert` porte bornes, divisions, débordements |
| Appels | `call`, `call.virtual`, `call.native` | Chaque appel nomme son bloc de nettoyage |

Exemple, pour `fn remplace(v: &mut [Log], i: usize, n: Log) { v[i] = n; }` :

```
bb0:
    %len = len *%v
    %ok  = lt %i, %len
    assert %ok, bounds(%i, %len)     unwind bb3
    drop (*%v)[%i]           -> bb1  unwind bb2
bb1:
    store (*%v)[%i], move %n
    ret
bb2 (nettoyage):
    store (*%v)[%i], move %n
    resume
bb3 (nettoyage):
    drop %n                  -> bb4
bb4 (nettoyage):
    resume
```

En mode debug, un vérificateur contrôle les types, les lectures de valeurs déplacées et les doubles drops.

### Drops et temporaires

La traduction suit l'état de chaque variable et champ : initialisé (drop en fin de portée), déplacé (aucun
drop) ou peut-être déplacé (drapeau testé avant le drop). La destruction d'un type est une fonction d'IL
générée une fois par type.

| Construction | Fin de vie du temporaire |
|---|---|
| `f(&g());`, `let _ = g();` | Fin de l'instruction |
| `let x = &g();` | Fin de la portée de `x` |
| Condition de `if` et `while`, opérandes de `&&` et `\|\|` | Fin de la condition ou de l'opérande |
| `match g() { … }` | Fin de l'instruction qui contient le `match` |
| `if let`, édition 2024 | Avant le bloc `else` |
| Dernière expression d'un bloc, édition 2024 | Avant les variables locales du bloc |

### Pont natif

L'ABI Rust n'étant pas stable, la VM passe par une crate de ponts générée, compilée par le même rustc et avec
les mêmes versions, options et `cfg` que le projet, mais optimisée. Chaque fonction y a une enveloppe
`extern "C" fn(args: *const *mut u8, ret: *mut u8, …) -> u8`. Au chargement, la VM compare la taille et
l'alignement de chaque type avec les siens et refuse les fonctions qui diffèrent.

- **Choix :** seules les dépendances nommées par `--natif` sont concernées, et seulement leurs fonctions chaudes.
- **À la demande :** un pont manquant est compilé en arrière-plan, puis réutilisé aux exécutions suivantes. En
  attendant, la fonction est interprétée.
- **Statiques :** une fonction qui touche un `static` modifiable ou un `thread_local` reste interprétée, car il en
  existerait deux copies. `--natif nom!` lève cette règle pour une dépendance.
- **`dyn Trait` :** un objet du programme est présenté au code natif par un mandataire, qui rappelle la VM pour
  chaque méthode. Accepté comme argument seulement, pour un trait sans paramètre ni type associé.
- **Panics :** l'enveloppe les arrête et rend un code. La VM les relance de son côté, avec leur charge si elle
  vient du programme, ou leur texte si elle vient du natif.
- **Restent interprétés :** les génériques instanciés avec un type ou une closure du workspace, et les fonctions
  dont un type permet d'atteindre un `dyn` ou un pointeur de fonction.

### Code C du projet

Cargo compile le C des dépendances en lançant leurs `build.rs`, ce qui a lieu de toute façon au chargement. Au
premier symbole absent du processus, la VM demande à Cargo quelles bibliothèques lier, les réunit en un objet partagé
dans `~/.cache/kaochbuan/c` et le charge. Les `#[link(name = …)]` sont suivis de la même façon. Un programme sans C ne
paie rien ; les autres, environ 65 ms par lancement.

- **Symboles cachés :** beaucoup d'archives cachent leurs symboles aux autres objets. La VM les lit dans la table
  complète de l'objet réuni, sans les confondre avec les fonctions `static` du C.
- **`--natif` :** une fonction qui appelle directement ce C reste interprétée, car le pont en lierait une deuxième copie.
- **Modification :** un fichier C ou un `build.rs` modifié redémarre le programme.

Essayé avec SQLite (`rusqlite`), zlib, `pcre2` et son JIT, `libgit2`, `stacker`, `ring` (AES-GCM,
ChaCha20, ECDSA, Ed25519) et des connexions TLS 1.2 et 1.3 en mémoire avec `rustls` : même sortie qu'en natif sur de
petits programmes.

### Copies corrigées de rust-analyzer

Trois crates de rust-analyzer, `hir-def`, `hir-expand` et `hir-ty`, sont copiées et corrigées dans `vendor/` : leurs erreurs
faussaient le code avant qu'il n'arrive à la VM. La liste des corrections est dans [`vendor/README.md`](../../vendor/README.md).

### Rechargement

Les appels passent par la table des fonctions. Les entrées modifiées changent ensemble ; les frames actives
finissent sur l'ancienne version.

Après la mise à jour de rust-analyzer, la VM compare l'IL des corps qu'il a recalculés : seuls ceux qui diffèrent
sont remplacés. Si autre chose qu'un corps change (constante, `impl`, `use`…), tout le code du workspace est
retraduit à la demande. Les fonctions du workspace ne sont jamais intégrées chez leurs appelants.

| Changement | Effet |
|---|---|
| Corps de fonction | Remplacé à chaud |
| Signature | Remplacée avec tous ses appelants |
| Fonction qui ne compile plus | Remplacée par un panic qui affiche l'erreur |
| Captures d'une closure, corps d'une `async fn` | Les valeurs existantes gardent l'ancien code |
| Valeur initiale d'un `static` | Ignorée jusqu'au redémarrage, avec un avertissement |
| Champs ou variantes d'un type | Redémarrage |
| Erreur de syntaxe | La version précédente continue, l'erreur est affichée |
| Fonction supprimée ou renommée | Retirée ; l'ancien code qui l'appelle encore garde l'ancienne version |
| Fichier ajouté, supprimé ou renommé | Pris en compte si un `mod` y mène, ignoré sinon |
| `Cargo.toml`, `build.rs`, fichier C, fichier inclus par `include_str!` ou `include_bytes!`, dépendance native | Redémarrage |

## Alternatives écartées

| Alternative | Raison |
|---|---|
| MIR de rust-analyzer tel quel | Résultats faux sans erreur ; aucun nettoyage prévu en cas de panic |
| MIR de rustc | Le plus fiable, mais ramène au coût de `cargo check`. Reste le repli si les types de rust-analyzer posent problème |
| Cranelift comme backend de rustc | Environ 7 % de CPU gagnés sur le `build` de ripgrep |
| WASM | Pas de types Rust ni de génériques, et mémoire séparée des dépendances natives |
| IL à pile, comme MSIL | Plus compact, mais plus d'instructions à interpréter |
| Génériques partagés par dictionnaires, comme la CLR | Complique l'IL pour un gain non démontré |
| Libérer la mémoire en arrière-plan, comme un GC | Mesuré avant les appels directs : de 2 % plus rapide à 28 % plus lent selon le programme. Ne jamais libérer est aussi plus lent, de 6 à 27 % |

## Conséquences

**Positives**

- Le délai visé devient plausible, car ni cargo ni rustc ne sont sur le chemin rapide.
- Un programme qui ne compile qu'en partie peut quand même tourner.
- Le même IL peut alimenter un interpréteur puis un JIT.

**Négatives**

- Nous devons reproduire exactement les règles de drop et de temporaires de Rust.
- rustc et rust-analyzer sont figés par paire de versions, et les API internes de rust-analyzer changent souvent.
- Du code refusé par le borrow checker peut s'exécuter jusqu'au verdict de `cargo check`, ou sans avertissement
  s'il est désactivé, avec un comportement indéfini possible.
- Les itérateurs avec closures sont interprétés, y compris dans les boucles chaudes.

## Validation

| Étape | Contenu | Terminée quand |
|---|---|---|
| 1. Noyau | IL, traduction, interpréteur | Aucun écart sur les cas sans allocation |
| 2. Pont minimal | Appel natif, `dyn Trait` rappelé, panic dans chaque sens | Les trois passent |
| 3. Génériques et `std` | Instanciation et ponts à la demande | Tous les cas du corpus sont identiques au natif |
| 4. Rechargement | Surveillance et table des fonctions | Moins de 100 ms sur ripgrep, machine au repos |
| 5. JIT | Cranelift, fonctions chaudes et stables | Seulement si l'étape 4 est trop lente |

Les cinq étapes sont réalisées. Le JIT n'était pas nécessaire au délai de rechargement ; il a été fait pour la
vitesse d'exécution.

### Résultats de l'étape 1

Terminée le 2026-12-23. Le corpus est passé de 103 à 159 cas ; 56 ont été ajoutés une fois la VM écrite, pour
vérifier qu'elle n'était pas ajustée aux premiers. Résultat : 154 identiques au natif, aucun écart, 5 échecs
explicites, tous sur `std` ou des dépendances (étapes 2 et 3).

Trois défauts de rust-analyzer sont contournés :

- **Ordre des champs :** quand le dernier champ d'une struct a un type `?Sized`, rustc le garde en dernier même
  si le type concret est dimensionné ; rust-analyzer le déplace. `RefCell<T>`, `Mutex<T>` et `array::IntoIter`
  sont concernés. Sans correction, le partage de mémoire avec du code natif serait impossible.
- **Spécialisation :** une méthode ou un type associé absent de l'implémentation spécialisée n'est pas cherché
  dans l'implémentation parente.
- **Fausses erreurs de type :** certaines égalités ne sont pas vues tant que les types sont génériques. Nous les
  vérifions à l'instanciation.

Pas encore fait : le vérificateur d'IL du mode debug.

### Résultats des étapes 2 à 5

Terminées le 2026-12-23 ; appels directs et threads parallèles ajoutés le 2026-12-24.

- **`std` et génériques (3) :** 191 cas du corpus sur 191 sont identiques au natif, avec et sans optimiseur ou JIT.
  Threads, canaux, `HashMap`, fichiers et `catch_unwind` compris, avec le vrai code de panic de `std`. ripgrep
  s'exécute entièrement dans la VM ; ses recherches donnent les mêmes lignes qu'en natif sur les essais faits.
- **Pont (2) :** appel natif, `dyn Trait` rappelé et panic dans chaque sens passent (`crates/cli/tests/bridge.rs`).
  Comme `std` et les dépendances s'interprètent, le pont ne sert plus qu'à la vitesse. Sur ripgrep il s'applique
  peu : 8 fonctions acceptées, 92 refusées pour `bstr`, `ignore` et `termcolor`.
- **Rechargement (4) :** 20 à 38 ms pour un corps de fonction de ripgrep, 48 à 91 ms pour un
  renommage ou un `mod`, machine calme, de la notification du fichier au nouveau code
  actif. Ce délai comprend 5 ms d'attente, car un éditeur écrit en plusieurs fois.
- **JIT (5) :** il compile sur un thread à part les fonctions déjà optimisées et toujours chaudes. Elles
  s'appellent directement entre elles, en lisant le code courant dans la table des fonctions : un rechargement
  prend donc effet à l'appel suivant. Pour un panic, une fonction pas encore compilée ou un arrêt demandé, le code
  machine se retire et l'interpréteur retrouve la pile qu'il aurait eue : panics et rechargement n'ont ainsi qu'une
  seule réalisation.
- **Allocateur :** le code machine appelle directement `alloc`, `dealloc` et `realloc`, ce qui retire 9 à 41 % du
  temps des quatre programmes d'allocation. Il ne vérifie plus le `Layout` : un `unsafe` fautif a un comportement
  indéfini, comme en natif, là où l'interpréteur peut signaler une erreur.
- **Intrinsèques de `std` :** lire ou assembler un pointeur large (`len`, découpage d'une slice) est une copie que
  l'optimiseur comprend. Le code machine fait lui-même `copy`, `copy_nonoverlapping`, `select_unpredictable` et
  `[x; n]` : sur place jusqu'à 64 octets de taille connue, sinon par `memmove` ou `memset`.
- **Threads :** le code déjà traduit s'exécute en parallèle, sans verrou. Traduire, optimiser et interroger
  rust-analyzer restent réservés à un thread à la fois. Un rechargement attend que chaque thread atteigne un point de
  passage (appel ou tour de boucle) ; avec 8 threads occupés à calculer, il a pris 7 ms sur un petit programme.

| Modification sur ripgrep | Délai mesuré |
|---|---|
| Corps, crate `rg` | 20 à 21 ms (47 ms au premier rechargement) |
| Corps, crate `searcher` | 23 à 27 ms |
| Corps, crate `printer` | 35 à 38 ms |
| Fonction renommée, crate `rg` | 48 à 58 ms |
| Fichier et son `mod` ajoutés, crate `rg` | 68 à 80 ms |
| Fichier et son `mod` retirés, crate `rg` | 84 à 91 ms |

Quatre ou cinq mesures par ligne. Quand la liste des éléments d'une crate change, rust-analyzer réanalyse tous ses corps déjà
utilisés : la VM répartit ce travail sur 8 threads au plus. Sur une machine très chargée, ces trois derniers cas
ont pris de 170 à 220 ms. Un fichier supprimé attend 20 ms de plus, car certains éditeurs l'effacent avant de le réécrire.

Le premier lancement reste plus lent : environ 1 s pour charger ripgrep dans rust-analyzer, puis 2 s de
traduction pour une petite recherche. Une modification de type repasse par là.

Autres défauts de rust-analyzer contournés : `format_args!` prolonge mal ses temporaires, un `#[cfg]` devant un
élément de `vec![…]` est mal rattaché, et des macros imbriquées de `std` (`syscall!`, `dlsym!`) sont perdues.

Limites connues :

- Linux x86-64 seulement.
- Toutes les opérations atomiques prennent l'ordre le plus strict : rust-analyzer ne donne pas celui du programme. Un
  ordre trop faible dans le programme peut donc passer inaperçu.
- Une statique dont l'initialisation appelle une fonction qui la mentionne pourrait être vue incomplète par un autre
  thread, si celui-ci appelle cette même fonction à cet instant. Cas non rencontré.
- Un panic qui traverse une fonction `extern "C"` devient une erreur, et les gestionnaires de signaux ne sont pas
  pris en charge.
- `asm!` n'est accepté que sans instruction, comme barrière d'optimisation.
- `#[global_allocator]` est ignoré : la VM garde son allocateur.
- Les options de lien des `build.rs` (`rustc-link-arg`) sont ignorées, et le C demande une commande `cc`.
- `#[target_feature]` : les processeurs sont vus comme limités à SSE2.

### Vitesse d'exécution

Quatorze petits programmes, temps CPU minimal, tout exécuté par la VM y compris `std`. Médiane de trois
passages le 2026-12-24, machine peu chargée.

| Programme | × natif debug | × natif release |
|---|---|---|
| Itérateurs et closures | 0,04 | 6 |
| `for` sur un intervalle | 0,1 | 1 |
| Tri de `std` | 0,1 | 4 |
| `Vec` : `push` et somme | 0,2 | 4 |
| Crible (accès indexés) | 0,6 | 2 |
| Lecture de texte | 0,6 | 12 |
| Petits `Vec` gardés puis libérés | 0,7 | 1 |
| Arithmétique | 0,8 | 1 |
| Matrices de flottants | 0,9 | 22 |
| Chaînes courtes (`to_string`) | 0,9 | 4 |
| Une `Box` par tour | 1,2 | 4 |
| Arbre de `Box` | 1,4 | 2 |
| Appels virtuels | 1,7 | 2 (0,5 selon le binaire natif, qui prend 24 ou 112 µs) |
| Appels récursifs | 2,3 | 5 |
| **Moyenne géométrique** | **0,5** | **3** |

Sans les quatre programmes d'allocation, ajoutés après coup, les moyennes sont de 0,4 et 4.

Sur les dix premiers programmes, les moyennes étaient de 50 et 530 sans optimisation de l'IL, de 10 et 86 avec
l'optimiseur sans JIT, de 1,0 et 10 quand chaque appel repassait par l'interpréteur (14 et 29 pour les appels
récursifs), et de 0,6 et 6 quand les intrinsèques de `std` sur les pointeurs et la mémoire passaient par une
fonction d'aide (30 × release pour le tri, 60 pour la lecture de texte). Les points faibles sont maintenant les
matrices de flottants et la lecture de texte.

Avec plusieurs threads, mesuré une ou deux fois sur 16 cœurs partagés avec d'autres programmes :

| Programme | 1 thread | 8 threads |
|---|---|---|
| Tables de hachage et tri, 48 tâches | 2,5 s | 0,39 s (× 6,4 ; natif × 7,8) |
| ripgrep, 44 000 fichiers Rust, chargement compris | 45 s | 12 s (46 s avec l'ancien verrou global) |

Cette décision est à revoir si :

- le délai complet dépasse la moitié de celui de `cargo check` ;
- rust-analyzer se trompe de type ou de méthode à une fréquence gênante ;
- la plupart des modifications demandent de recompiler le pont.

## Questions ouvertes

- Un `TypeId` calculé par la VM peut-il être identique à celui de rustc ? Sinon `Any` échoue à la frontière.
- D'où viennent les 6 résultats faux non expliqués ? Au moins un (`for` sur un tableau) vient de l'erreur de
  layout décrite plus haut.
- Les gains tiennent-ils sur un gros projet avec beaucoup de proc-macros ?

Mesures reproductibles avec [`bench/`](../../bench/README.md).
