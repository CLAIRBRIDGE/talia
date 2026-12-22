----------------------------- MODULE FairStep -------------------------------
(* B's step from 2 to 3 is an A step: Next never takes A itself, but the     *)
(* cycle 2, 3, 2, 3 takes A steps infinitely often and is strongly fair.     *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 2 /\ x' = 3
Up == x < 2 /\ x' = x + 1
B == x = 2 /\ x' = 3
C == x = 3 /\ x' = 2
Next == Up \/ (x < 2 /\ A) \/ B \/ C \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Up) /\ SF_x(A)
Stay == <>[](x = 3)
=============================================================================
