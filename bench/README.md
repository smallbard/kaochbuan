# rust-vm-bench

Mesure le délai « fichier modifié → MIR à jour » avec rust-analyzer (tag 2026-12-21), et le compare
à cargo incrémental sur les mêmes modifications. Travailler sur une **copie** du projet : les sources
sont modifiées puis restaurées (pas en cas de kill). Lancer les commandes une par une, machine au repos.

    cargo build --release
    X=target/release/rust-vm-bench
    $X ra    <projet> scenarios/ripgrep.json 10          # --deps : ajoute le MIR des dépendances et de std (~1 min)
    $X cargo <projet> scenarios/ripgrep.json 10 /tmp/t-check check
    $X cargo <projet> scenarios/ripgrep.json 10 /tmp/t-build build

Un scénario = un fichier, une ancre unique après laquelle insérer du code, et la fonction attendue.

Limites : un MIR produit n'est pas forcément identique à celui de rustc ; la monomorphisation, la
génération de l'IL et la latence de surveillance des fichiers ne sont pas mesurées.

## Test d'exactitude

    $X exact conformance                 # tout le corpus (103 cas)
    $X exact conformance drops:: --mir   # filtre par nom, avec le MIR

`conformance/` contient des cas qui renvoient une trace (valeurs, ordre des drops). Chaque cas est exécuté
en natif puis par l'interpréteur MIR de rust-analyzer. « DIVERGENT » = résultat faux sans erreur ;
« échec » = pas de résultat. Une divergence peut venir du MIR **ou** de l'interpréteur : lire le MIR pour trancher.
