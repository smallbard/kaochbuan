# ADR 0003 : `async` devient une machine à états dans l'IL

- **Statut :** proposé
- **Date :** 2026-12-24
- **Complète :** [ADR 0001](0001-il-dedie-a-partir-de-rust-analyzer.md)

## Contexte

La VM refuse tout programme qui utilise `async` : rust-analyzer donne le type d'un futur, mais ni son corps
exécutable ni sa disposition en mémoire. Or un futur est une valeur ordinaire. Il peut être déplacé avant son premier
`poll`, détruit à n'importe quel `.await`, se référencer lui-même une fois épinglé, et être rangé dans un autre
futur, une `Box` ou un `dyn Future`.

## Décision

1. **Chaque corps `async` est traduit une fois en IL**, comme une closure qui prend ses captures par valeur, avec une
   instruction de plus : `yield`, qui a deux suites, la reprise et l'abandon.
2. **Une passe le transforme ensuite en deux fonctions d'IL ordinaires** : `poll` et la destruction du futur. Cette
   passe vient après celle des drops : les drapeaux de destruction sont donc conservés comme les autres variables.
3. **Le futur contient son état, ses captures et les variables qui survivent à un `.await`.** Il n'y a pas d'allocation
   cachée. L'interpréteur, l'optimiseur et le JIT ne changent pas.

| État | `poll` | Destruction |
|---|---|---|
| Jamais lancé | Exécute le début du corps | Détruit les captures |
| Suspendu au `.await` n° k | Reprend après lui | Détruit ce qui est vivant à cet endroit, dans l'ordre de Rust |
| Terminé | Panique, même message que rustc | Rien |
| Interrompu par un panic | Panique, même message que rustc | Rien : le déroulement a déjà tout détruit |

`poll` note « interrompu » en entrant, puis l'état réel en sortant : un panic n'a donc besoin d'aucun traitement propre.

### Ce qui est conservé

Une variable est conservée si elle est lue après un `.await`, ou si son adresse a été prise avant lui. Ses accès visent
alors directement le futur : son adresse ne bouge plus tant que le futur est épinglé.

Deux variables conservées partagent leur place si elles ne sont jamais utiles en même temps. Sans cela, la taille d'un
futur doublerait à chaque niveau d'une fonction qui en attend deux autres.

### Rechargement

La règle de l'ADR 0001 s'applique : un futur déjà créé garde l'ancien code. Comme un futur contient ceux qu'il attend,
elle s'étend de proche en proche : une fonction qui renvoie un futur modifié garde son ancienne version chez ses
anciens appelants. Les fonctions ordinaires qu'un ancien futur appelle prennent, elles, leur nouveau code.

Un ancien futur peut avoir besoin d'un code qu'aucun n'avait encore atteint, comme sa propre destruction. Ce code est
donc traduit juste avant d'appliquer les modifications, tant que l'ancienne source est connue, pour tous les futurs
des fichiers modifiés et ceux qui les contiennent.

## Alternatives écartées

| Alternative | Raison |
|---|---|
| Cadre complet conservé dans le futur | Plus simple, mais chaque futur contiendrait tous les temporaires de son corps et de ceux qu'il attend |
| Cadre sur le tas, derrière un pointeur | Taille fixe et rechargement plus facile, mais une allocation par appel, et une erreur là où `size_of_val` et `Box::pin` donnent la vraie taille en natif |
| Une pile par futur | Les adresses changeraient quand le futur est déplacé avant son premier `poll`, et un futur abandonné devrait dérouler une pile arrêtée |
| MIR de rust-analyzer | Il ne traduit pas les corps `async` |

## Conséquences

- **Taille des types :** `size_of_val` d'un futur est cohérent dans la VM, mais diffère de rustc, dont l'algorithme
  dépend de son MIR. Un programme qui affiche ou vérifie cette taille se comporte autrement qu'en natif. rustc ne la
  garantit pas non plus d'une version à l'autre.
- **Pont natif :** un futur du programme ne peut pas passer dans une fonction native, car sa disposition n'est pas celle
  de rustc. Les fonctions génériques instanciées avec lui restent interprétées, comme pour une closure.
- **Rechargement :** une tâche qui tourne depuis le démarrage, comme la boucle d'un serveur, garde l'ancien code des
  fonctions `async` qu'elle attend directement. Il faut relancer le programme pour le voir changer.
- **Traduction :** connaître la taille d'un futur oblige à traduire son corps, et ceux des futurs qu'il contient, dès
  que la fonction qui le crée est traduite.

## Limites

- Les générateurs instables (`gen`, `async gen`, `#[coroutine]`) sont refusés par une erreur claire.
- Cette traduction anticipée s'arrête à 4000 fonctions et ne suit que les fichiers modifiés. Un ancien futur qui atteint
  du code resté en dehors s'arrête sur une erreur claire : la source de cette version n'existe plus.
