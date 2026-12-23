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
4. **Exécution mixte** : le workspace est interprété, les dépendances et `std` restent natives, dans la même
   mémoire et avec les mêmes layouts.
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

L'ABI Rust n'étant pas stable, la VM passe par une crate de ponts générée, compilée par le même rustc que les
dépendances : `unsafe extern "C-unwind" fn pont_42(args: *const *mut u8, ret: *mut u8)`. Elle contient aussi
des assertions sur la taille, l'alignement et les offsets accessibles des types partagés.

- Un pont manquant est compilé en arrière-plan. En attendant, la fonction est interprétée depuis ses sources,
  sauf si elle touche un `static` ou `thread_local` privé, dont il existerait alors deux copies.
- Un générique de dépendance instancié avec un type ou une closure du workspace est interprété.
- Les vtables créées par la VM contiennent de petites fonctions natives qui rappellent l'interpréteur.

### Rechargement

Les appels passent par la table des fonctions. Les entrées modifiées changent ensemble ; les frames actives
finissent sur l'ancienne version.

| Changement | Effet |
|---|---|
| Corps de fonction | Remplacé à chaud |
| Signature | Remplacée avec tous ses appelants |
| Fonction qui ne compile plus | Remplacée par un panic qui affiche l'erreur |
| Captures d'une closure, corps d'une `async fn` | Les valeurs existantes gardent l'ancien code |
| Valeur initiale d'un `static` | Ignorée jusqu'au redémarrage, avec un avertissement |
| Champs ou variantes d'un type | Redémarrage |

## Alternatives écartées

| Alternative | Raison |
|---|---|
| MIR de rust-analyzer tel quel | Résultats faux sans erreur ; aucun nettoyage prévu en cas de panic |
| MIR de rustc | Le plus fiable, mais ramène au coût de `cargo check`. Reste le repli si les types de rust-analyzer posent problème |
| Cranelift comme backend de rustc | Environ 7 % de CPU gagnés sur le `build` de ripgrep |
| WASM | Pas de types Rust ni de génériques, et mémoire séparée des dépendances natives |
| IL à pile, comme MSIL | Plus compact, mais plus d'instructions à interpréter |
| Génériques partagés par dictionnaires, comme la CLR | Complique l'IL pour un gain non démontré |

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

### Vitesse de l'interpréteur

Dix petits programmes, temps CPU minimal, tout interprété y compris `std`. Machine chargée : compter environ
±25 % sur chaque ligne.

| Programme | × natif debug | × natif release |
|---|---|---|
| Appels récursifs | 21 | 83 |
| Matrices de flottants | 28 | 930 |
| Appels virtuels | 35 | 57 |
| Tri de `std` | 38 | 1 400 |
| Crible (accès indexés) | 49 | 170 |
| `for` sur un intervalle | 62 | 640 |
| Itérateurs et closures | 63 | 9 200 |
| Arithmétique | 74 | 150 |
| Lecture de texte | 94 | 1 200 |
| `Vec` : `push` et somme | 98 | 1 600 |
| **Moyenne géométrique** | **50** | **530** |

Une instruction coûte 4 à 6 ns. L'IL n'est pas optimisé : la boucle arithmétique exécute 20 instructions par
tour, dont beaucoup de copies, de sauts et d'affectations de `()`, et un tour de `for` sur un intervalle en
exécute 62, surtout dans `std`. Le pont natif (étape 2) supprimera une partie de ce coût pour les fonctions de
dépendances non génériques, pas pour les itérateurs avec closures.

Cette décision est à revoir si :

- le délai complet dépasse la moitié de celui de `cargo check` ;
- rust-analyzer se trompe de type ou de méthode à une fréquence gênante ;
- la plupart des modifications demandent de recompiler le pont.

## Questions ouvertes

- Un `TypeId` calculé par la VM peut-il être identique à celui de rustc ? Sinon `Any` échoue à la frontière.
- D'où viennent les 6 résultats faux non expliqués ? Au moins un (`for` sur un tableau) vient de l'erreur de
  layout décrite plus haut.
- Un JIT Cranelift paresseux peut-il remplacer l'interpréteur dès le départ ? L'interpréteur
  est environ 50 fois plus lent que le natif debug ; reste à mesurer le délai de compilation de Cranelift.
- Les gains tiennent-ils sur un gros projet avec beaucoup de proc-macros ?

Mesures reproductibles avec [`bench/`](../../bench/README.md).
