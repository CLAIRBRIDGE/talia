------------------------------- MODULE AnnotFile -------------------------------
(* The spec of Annot.tla with its types in AnnotFile.types. *)
EXTENDS Naturals
CONSTANT Node
VARIABLES seen, up
IsUp(n) == up[n]
Init == seen = {} /\ up = [n \in Node |-> FALSE]
Next == \E n \in Node : ~IsUp(n) /\ up' = [up EXCEPT ![n] = TRUE] /\ UNCHANGED seen
Empty == seen = {}
SomeDown == \E n \in Node : ~IsUp(n)
================================================================================
