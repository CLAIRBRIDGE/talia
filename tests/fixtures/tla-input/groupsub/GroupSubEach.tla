---------------------------- MODULE GroupSubEach ----------------------------
(* The formula is fair to the group as a whole, not to each p: Work(1) steps   *)
(* keep it fair while x stays 0; fairness to each p would force Work(2).       *)
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Proc == {1, 2}
Recv(p) == y' = 1 - y
Work(p) == x' = IF p = 2 THEN 1 ELSE x
Spin(p) == x' = x
Step(p) == Recv(p) /\ (Work(p) \/ Spin(p))
Next == \E p \in Proc : Step(p)
Init == x = 0 /\ y = 0
Spec == Init /\ [][Next]_vars /\ WF_vars(\E p \in Proc : Recv(p) /\ Work(p))
SpecEach == Init /\ [][Next]_vars /\ \A p \in Proc : WF_vars(Recv(p) /\ Work(p))
Live == <>(x = 1)
=============================================================================
