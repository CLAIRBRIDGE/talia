----------------------------- MODULE FairGuard ------------------------------
(* WF_x(A) where Next calls A only behind the guard x < 2, which A's own test *)
(* x >= 2 contradicts: Next never takes A. ENABLED A (TLA+: of A itself) is  *)
(* TRUE at x = 2, so a behavior that stays at x = 2 is not fair to A.         *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x >= 2 /\ x' = x + 1 /\ y' = y
Up == x < 2 /\ x' = x + 1 /\ y' = y
Next == Up \/ (x < 2 /\ A) \/ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>> /\ WF_x(A)
SpecUp == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(A)
SpecBare == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up)
Live == <>(x = 3)
Two == <>(x = 2)
=============================================================================
