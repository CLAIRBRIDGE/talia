------------------------------ MODULE ParamVar ------------------------------
(* Refused: the argument of P is a VARIABLE.                                   *)
EXTENDS Naturals
CONSTANTS Nodes, Fn
VARIABLE x
P(F, K) == INSTANCE ParamLib
Ident == [n \in Nodes |-> n]
Init == x = 1
Next == x' = 3 - x
Inv == P(Fn, x)!Id = x
=============================================================================
