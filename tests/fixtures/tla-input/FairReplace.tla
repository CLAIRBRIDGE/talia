------------------------------ MODULE FairReplace ------------------------------
(* WF of A \/ B where A and B are plain choices of Next: the group takes     *)
(* their place in Next. C is not fair.                                       *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 1 /\ x' = 2
C == x = 2 /\ x' = 0
Next == A \/ B \/ C
Spec == Init /\ [][Next]_x /\ WF_x(A \/ B)
Reaches == <>(x = 2)
Loops == []<>(x = 0)
================================================================================
