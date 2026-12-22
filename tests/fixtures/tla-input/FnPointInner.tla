---- MODULE FnPointInner ----
\* The module that FnPointInst instances.
EXTENDS Naturals
VARIABLE pc
IInit == pc = [p \in 0..2 |-> 10 * p]
INext == pc' = [pc EXCEPT ![1] = 10]
ISpec == IInit /\ [][INext]_pc
Read(k) == pc[k]
====
