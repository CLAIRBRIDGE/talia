----------------------------- MODULE FairCap --------------------------------
(* N moved instances WF_x(A(i)): each one doubles the liveness check.        *)
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Up == x < 30 /\ x' = x + 1
A(i) == x >= 30 /\ x' = (x + i) % 31
Next == Up \/ (\E i \in 1 .. N : x < 0 /\ A(i)) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Up) /\ \A i \in 1 .. N : WF_x(A(i))
Live == <>(x = 30)
=============================================================================
