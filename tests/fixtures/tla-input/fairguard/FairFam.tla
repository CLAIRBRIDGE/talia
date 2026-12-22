----------------------------- MODULE FairFam --------------------------------
(* A family of fair instances: Next takes A(1) as a whole alternative and    *)
(* A(i) only behind x > 5, so \A i \in S : WF_x(A(i)) is a premise. In Spec, *)
(* A(3) is enabled at x = 1 and never occurs: no behavior is fair.           *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
A(i) == x < i /\ x' = x + 1
Next == A(1) \/ (\E i \in {1, 3} : x > 5 /\ A(i)) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ \A i \in {1, 3} : WF_x(A(i))
SpecOne == Init /\ [][Next]_x /\ \A i \in {1} : WF_x(A(i))
SpecNone == Init /\ [][Next]_x /\ \A i \in {} : WF_x(A(i))
Live == <>(x = 2)
=============================================================================
