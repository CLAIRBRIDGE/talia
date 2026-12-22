------------------------------ MODULE GroupSub ------------------------------
(* Fairness on a conjunction that matches Step part by part, with a disjunct   *)
(* of Step left out. Spin can repeat forever, so                               *)
(* WF of the formula and WF of the whole Step give different verdicts.         *)
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Proc == {1, 2}
Recv(p) == y' = 1 - y
Work(p) == x < 2 /\ x' = x + 1
Spin(p) == x' = x
Step(p) == Recv(p) /\ (Work(p) \/ Spin(p))
Next == \E p \in Proc : Step(p)
Init == x = 0 /\ y = 0
Spec == Init /\ [][Next]_vars /\ WF_vars(\E p \in Proc : Recv(p) /\ Work(p))
SpecDisj == Init /\ [][Next]_vars /\ WF_vars(\E p \in Proc : Recv(p) /\ (Work(p) \/ Spin(p)))
SpecPlain == Init /\ [][Next]_vars
Live == <>(x = 2)
=============================================================================
