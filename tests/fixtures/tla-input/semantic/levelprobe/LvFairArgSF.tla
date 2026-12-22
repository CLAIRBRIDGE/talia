---- MODULE LvFairArgSF ----
VARIABLE x
Step(p) == x' = p
Fair(A(_)) == \A p \in {1, 2} : SF_x(A(p))
Spec == x = 0 /\ [][\E p \in {1, 2} : Step(p)]_x /\ Fair(Step)
====
