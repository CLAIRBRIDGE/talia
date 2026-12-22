------------------------------- MODULE SymOne -------------------------------
(* SYMMETRY over sets of one element, as in Paxos/MCPaxos: the only         *)
(* permutation of {a1} or {v1} is the identity, so TLC's reduction merges   *)
(* no two states. Acc is a definition, Val a cfg set; Big has two elements. *)
EXTENDS Naturals, TLC
CONSTANTS a1, a2, v1, Val
VARIABLES owner, val, n
Acc == {a1}
Big == {a1, a2}
Sym == Permutations(Acc) \cup Permutations(Val)
SymBig == Permutations(Big) \cup Permutations(Val)
Init == owner = a1 /\ val \in Val /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ owner' \in Acc /\ val' \in Val
Small == n <= 3 /\ owner = a1 /\ owner \in Big
Two == n < 2
=============================================================================
