---- MODULE LvFairArg ----
VARIABLE x
vars == x
Init == x = 0
Step(p) == x' = p
Next == \E p \in {1, 2} : Step(p)
Fair(A(_)) == \A p \in {1, 2} : WF_vars(A(p))
Spec == Init /\ [][Next]_vars /\ Fair(Step)
====
