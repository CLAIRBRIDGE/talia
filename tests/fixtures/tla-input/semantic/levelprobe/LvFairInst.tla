---- MODULE LvFairInst ----
VARIABLE x
Step(p) == x' = p
I == INSTANCE LvFairM WITH Op <- Step
Spec == [][\E p \in {1, 2} : Step(p)]_x /\ I!FairM
====
