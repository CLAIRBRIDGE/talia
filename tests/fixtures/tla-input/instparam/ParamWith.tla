------------------------------ MODULE ParamWith ------------------------------
(* Refused (INST4, as before section 25): an instance with parameters and WITH. *)
EXTENDS Naturals
CONSTANTS Nodes, Fn
VARIABLE x
P(K) == INSTANCE ParamLib WITH F <- Fn
Ident == [n \in Nodes |-> n]
Init == x = 1
Next == x' = 3 - x
Inv == \A k \in Nodes : P(k)!Id = k
=============================================================================
