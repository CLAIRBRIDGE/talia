----------------------------- MODULE FairOver -------------------------------
(* ENABLED A computes x + 1 at x = 2147483647: TLC stops with an overflow.   *)
EXTENDS Naturals
VARIABLE x
Init == x = 2147483646
Up == x < 2147483647 /\ x' = x + 1
A == x >= 2147483647 /\ x' = x + 1
Next == Up \/ (x < 0 /\ A) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(A)
Live == <>(x = 0)
=============================================================================
