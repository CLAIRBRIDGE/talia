---------------------------- MODULE FairGuardArg ----------------------------
(* As FairGuard: Next calls A only behind x < 2, here as the argument of an  *)
(* operator.                                                                  *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x >= 2 /\ x' = x + 1 /\ y' = y
Up == x < 2 /\ x' = x + 1 /\ y' = y
Guard(act) == x < 2 /\ act
Next == Up \/ Guard(A) \/ UNCHANGED <<x, y>>
SpecUp == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(A)
Live == <>(x = 3)
=============================================================================
