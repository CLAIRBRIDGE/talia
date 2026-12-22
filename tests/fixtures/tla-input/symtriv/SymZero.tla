------------------------------- MODULE SymZero ------------------------------
(* SYMMETRY with a set of no element (E = {} in the cfg) beside a set of    *)
(* one element: Permutations({}) holds only the empty function.             *)
EXTENDS Naturals, TLC
CONSTANTS a1, E
VARIABLES owner, n
Acc == {a1}
Sym == Permutations(Acc) \cup Permutations(E)
Init == owner = a1 /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ owner' \in Acc
Small == n <= 3
=============================================================================
