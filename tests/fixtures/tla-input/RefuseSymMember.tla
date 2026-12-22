---------------------------- MODULE RefuseSymMember ---------------------------
(* A member of a SYMMETRY set named in the behavior: refused at its place.     *)
EXTENDS Naturals, TLC
CONSTANTS a1, a2, Proc
VARIABLE owner
Init == owner = a1
Next == \E p \in Proc : owner' = p
Sym == Permutations(Proc)
================================================================================
