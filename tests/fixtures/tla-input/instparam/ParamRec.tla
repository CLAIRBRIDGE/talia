------------------------------ MODULE ParamRec ------------------------------
(* Refused: a RECURSIVE definition of the instanced module reads K.            *)
EXTENDS Naturals
VARIABLE x
P(K) == INSTANCE ParamRecLib
Init == x = 1
Next == x' = 3 - x
Inv == \A k \in {1, 2} : P(k)!Top = k
=============================================================================
