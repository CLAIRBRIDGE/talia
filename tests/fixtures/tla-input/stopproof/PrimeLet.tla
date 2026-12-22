---- MODULE PrimeLet ----
(* Primed call rule, neighbour: `v'` with `v` a LET name for val is a write of val  *)
(* in TLC; the domain scan is lost and the CHOOSE condition is refused.   *)
EXTENDS Integers
Nodes == 1 .. 3
VARIABLE val
Init == val = [n \in Nodes |-> 0]
Next == \E n \in Nodes : LET v == val IN val[n] < 2 /\ v' = [val EXCEPT ![n] = @ + 1]
Some0 == (CHOOSE n \in Nodes : val[n] = 0 \/ n = 3) \in Nodes
====
