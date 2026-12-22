----------------------------- MODULE FairUnset ------------------------------
(* A sets x' and leaves y' free (TLA+: any value). B's steps change x as A   *)
(* does, so they are A steps: a fair behavior toggles x forever.             *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = 1 - x
B == x' = 1 - x /\ y' = 1 - y
Next == (x = 5 /\ A /\ y' = y) \/ B \/ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>> /\ WF_x(A)
Live == <>[](x = 0)
=============================================================================
