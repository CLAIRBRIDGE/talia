---------------------------- MODULE FairGuardLet ----------------------------
(* As FairGuard: Next calls A only behind x < 2, here through a LET name.    *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x >= 2 /\ x' = x + 1 /\ y' = y
Up == x < 2 /\ x' = x + 1 /\ y' = y
Next == LET G == x < 2 /\ A IN Up \/ G \/ UNCHANGED <<x, y>>
SpecUp == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(A)
Live == <>(x = 3)
=============================================================================
