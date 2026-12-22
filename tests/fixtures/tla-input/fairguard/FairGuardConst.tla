--------------------------- MODULE FairGuardConst ---------------------------
(* Fairness on two instances of A: Next takes A(1) as a whole alternative    *)
(* and A(3) only behind x > 5. ENABLED A(3) is TRUE at x = 1 and A(3) never  *)
(* occurs, so no behavior is fair.                                            *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
A(i) == x < i /\ x' = x + 1
Next == A(1) \/ (x > 5 /\ A(3)) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(A(1)) /\ WF_x(A(3))
Live == <>(x = 2)
=============================================================================
