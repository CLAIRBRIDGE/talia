----------------------------- MODULE FairKeep -------------------------------
(* A's first alternative keeps x and is always enabled; its second one is    *)
(* never enabled. ENABLED <<A>>_x is FALSE everywhere: the behavior that     *)
(* stops at x = 2 is fair, and Live is violated.                             *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == (x' = x) \/ (x > 5 /\ x' = x + 1)
Up == x < 2 /\ x' = x + 1
Next == Up \/ (x > 5 /\ A) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Up) /\ WF_x(A)
Live == <>(x = 3)
=============================================================================
