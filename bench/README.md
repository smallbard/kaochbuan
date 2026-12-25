# rust-vm-bench

Mesure le délai « fichier modifié → MIR à jour » avec rust-analyzer (tag 2026-12-21), et le compare
à cargo incrémental sur les mêmes modifications. Travailler sur une **copie** du projet : les sources
sont modifiées puis restaurées (pas en cas de kill). Lancer les commandes une par une, machine au repos.

    cargo build --release                      # depuis la racine du dépôt ou bench/
    cd bench; X=../target/release/rust-vm-bench
    $X ra    <projet> scenarios/ripgrep.json 10          # --deps : ajoute le MIR des dépendances et de std (~1 min)
    $X cargo <projet> scenarios/ripgrep.json 10 /tmp/t-check check
    $X cargo <projet> scenarios/ripgrep.json 10 /tmp/t-build build

Un scénario = un fichier, une ancre unique après laquelle insérer du code, et la fonction attendue.

Limites : un MIR produit n'est pas forcément identique à celui de rustc ; la monomorphisation, la
génération de l'IL et la latence de surveillance des fichiers ne sont pas mesurées.

## Vitesse de l'interpréteur

    $X speed conformance          # temps CPU de la VM, comparé au natif debug et release (~1 min)
    $X speed conformance arith --il

Les programmes sont dans `conformance/src/speed.rs`. « jit » = fonctions compilées en code machine.

## Test d'exactitude

    $X exact conformance                 # tout le corpus (220 cas) sur la VM kaochbuan
    $X exact conformance drops:: --il    # filtre par nom, avec notre IL
    $X exact conformance drops:: --ra    # interpréteur MIR de rust-analyzer ; --mir affiche son MIR
    KAO_TRACE=1 $X exact conformance drops::boxed_dyn   # trace des appels sur stderr

`conformance/` contient des cas qui renvoient une trace (valeurs, ordre des drops). Chaque cas est exécuté
en natif puis par la VM. « DIVERGENT » = résultat faux sans erreur ;
« échec » = pas de résultat. Une divergence peut venir de la traduction **ou** de l'interpréteur : lire l'IL pour trancher.

Chaque cas passe aussi par une machine qui optimise et compile tout dès le deuxième appel.

    $X scan conformance                  # macros que rust-analyzer ne résout pas, dans tout le graphe de crates

Variables utiles, aussi pour `kaochbuan` :

| Variable | Effet |
|---|---|
| `KAO_NO_OPT=1`, `KAO_NO_JIT=1` | Sans optimiseur (donc sans JIT), ou sans JIT |
| `KAO_THREADS=n` | Nombre de threads pour résoudre les noms (8 au plus par défaut) ; 1 : tout à la suite |
| `KAO_OPT_MAX=n` | N'optimise que n fonctions, pour isoler un défaut |
| `KAO_CODE=nom` | Affiche le code d'une fonction, avant et après optimisation |
| `KAO_JIT_LOG=1`, `KAO_PONT_LOG=1` | Échecs du JIT ; fonctions prises ou refusées par le pont |
| `MALLOC_PERTURB_=170` | (glibc) Salit la mémoire libérée : révèle les lectures après libération |
