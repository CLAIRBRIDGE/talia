---- MODULE ChSymPick ----
\* A CHOOSE over the values of the set that SYMMETRY
\* permutes. Talia's checker refuses a pick there, so the import refuses it.
EXTENDS TLC
CONSTANT P
VARIABLE x
Perms == Permutations(P)
Init == x = CHOOSE p \in P : TRUE
Next == UNCHANGED x
====
