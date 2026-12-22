------------------------------ MODULE ParamOpArg ------------------------------
(* Refused (INST4): arguments on the operator, P(Fn, k)!Plus(1).               *)
EXTENDS Naturals
CONSTANTS Nodes, Fn
VARIABLE x
P(F, K) == INSTANCE ParamLib
Ident == [n \in Nodes |-> n]
Init == x = 1
Next == x' = 3 - x
Inv == \A k \in Nodes : P(Fn, k)!Plus(1) = k + 1
=============================================================================
