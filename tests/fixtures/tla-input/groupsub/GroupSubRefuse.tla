--------------------------- MODULE GroupSubRefuse ---------------------------
(* Refused: a conjunction that does not match a call                           *)
(* of Next part by part (the gate's case A /\ A against x < 2 /\ A, the parts  *)
(* in another order, a conjunct left out, a disjunct that Step does not have). *)
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Proc == {1, 2}
A == x' = x + 1 /\ y' = y
Up == y < 1 /\ y' = y + 1 /\ x' = x
GuardA == x < 2 /\ A
Recv(p) == y' = 1 - y
Mark(p) == TRUE
Work(p) == x < 2 /\ x' = x + 1
Spin(p) == x' = x
Jump(p) == x' = 2
Step(p) == Recv(p) /\ Mark(p) /\ (Work(p) \/ Spin(p))
Next == (\E p \in Proc : Step(p)) \/ Up \/ GuardA
Init == x = 0 /\ y = 0
SpecGuard == Init /\ [][Next]_vars /\ WF_vars(A /\ A)
SpecOrder == Init /\ [][Next]_vars /\ WF_vars(\E p \in Proc : Mark(p) /\ Recv(p) /\ Work(p))
SpecDrop == Init /\ [][Next]_vars /\ WF_vars(\E p \in Proc : Recv(p) /\ Work(p))
SpecForeign == Init /\ [][Next]_vars /\ WF_vars(\E p \in Proc : Recv(p) /\ Mark(p) /\ (Work(p) \/ Jump(p)))
Live == <>(x = 2)
=============================================================================
