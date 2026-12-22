---- MODULE ChSymOther ----
\* Under SYMMETRY, a CHOOSE over values that the
\* permutation does not touch (strings) is the one element, as without it.
EXTENDS TLC
CONSTANT P
VARIABLES x, d
Perms == Permutations(P)
Init == x \in P /\ d = "left"
Next == /\ d' = CHOOSE e \in {"left", "right"} : e # d
        /\ x' = x
Inv == d \in {"left", "right"}
====
