---- MODULE LvFairM ----
CONSTANT Op(_)
VARIABLE x
FairM == \A p \in {1, 2} : WF_x(Op(p))
====
