---- MODULE FairGuardInner ----
EXTENDS Naturals
VARIABLE x
A == x >= 2 /\ x' = x + 1
Up == x < 2 /\ x' = x + 1
Next == Up \/ (x < 2 /\ A) \/ UNCHANGED x
Spec == x = 0 /\ [][Next]_x /\ WF_x(Up) /\ WF_x(A)
====
