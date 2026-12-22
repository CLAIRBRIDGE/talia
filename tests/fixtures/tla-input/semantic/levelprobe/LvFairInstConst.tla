---- MODULE LvFairInstConst ----
VARIABLE x
Same(p) == p
I == INSTANCE LvFairM WITH Op <- Same
Spec == I!FairM
====
