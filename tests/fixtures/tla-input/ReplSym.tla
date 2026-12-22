------------------------------- MODULE ReplSym --------------------------------
(* SymDef with SYMMETRY over the CONSTANT Proc, which the cfg replaces by a    *)
(* definition whose body is a set of cfg model values.                        *)
EXTENDS Naturals, TLC
CONSTANTS a1, a2, a3, Proc
VARIABLES owner, count
MCProc == {a1, a2, a3}
Sym == Permutations(Proc)
Init == owner \in Proc /\ count = 0
Next == count < 2 /\ \E p \in Proc : owner' = p /\ count' = count + 1
TypeOK == owner \in Proc /\ count \in 0..2
================================================================================
