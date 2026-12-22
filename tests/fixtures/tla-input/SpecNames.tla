------------------------------- MODULE SpecNames -------------------------------
(* The spec through two names (QueensPluscal: LiveSpec == Spec /\ Liveness):  *)
(* Reaches holds only with the fairness that Live adds.                        *)
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Next == x < 2 /\ x' = x + 1
Safe == Init /\ [][Next]_vars
Live == WF_vars(Next)
LiveSpec == Safe /\ Live
Top == LiveSpec
Reaches == <>(x = 2)
================================================================================
