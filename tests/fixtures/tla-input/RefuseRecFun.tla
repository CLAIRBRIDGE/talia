------------------------------ MODULE RefuseRecFun -----------------------------
(* A recursive call whose argument is a bound name that no range below the   *)
(* key bounds: no measure in the text, so the import refuses it.             *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Reach == LET R[b \in 0..3] == b = 0 \/ \E c \in 0..3 : c < b /\ R[c]
         IN  R[3]
================================================================================
