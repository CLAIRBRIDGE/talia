------------------------------- MODULE Counter -------------------------------
(* A counter that wraps at N. Fairness on Next, a state invariant, a step     *)
(* property and a liveness property.                                          *)
EXTENDS Naturals
CONSTANT N
VARIABLE x
vars == <<x>>
Init == x = 0
Inc == x < N /\ x' = x + 1
Reset == x = N /\ x' = 0
Next == Inc \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
InRange == x \in 0..N
TypeOK == x \in Nat
Back == []<>(x = 0)
Up == [][x' > x \/ x' = 0]_x
==============================================================================
