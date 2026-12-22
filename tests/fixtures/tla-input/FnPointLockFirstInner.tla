---- MODULE FnPointLockFirstInner ----
\* The PlusCal form of LockHS / Peterson, instanced by FnPointLock (the compare of pc first in Init).
EXTENDS Naturals
VARIABLES pc, lk
IInit == /\ pc = [p \in 0..2 |-> IF p = 0 THEN "z" ELSE "a"]
         /\ lk = 1
a(self) == /\ pc[self] = "a"
            /\ pc' = [pc EXCEPT ![self] = "b"]
            /\ lk' = lk
b(self) == /\ pc[self] = "b"
            /\ pc' = [pc EXCEPT ![self] = "a"]
            /\ lk' = lk
INext == \E self \in 1..2 : a(self) \/ b(self)
ISpec == IInit /\ [][INext]_<<pc, lk>>
IRead(k) == pc[k]
====
