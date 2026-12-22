---- MODULE FnPointLockDiv ----
\* The PlusCal form of LockHS / Peterson. Bar stops at p = 0 once st[1] = "b"
\* (kinds Case, Div; Ok: the control); no guard of the instanced actions reads p = 0.
EXTENDS Naturals
VARIABLE st
Bar == [p \in 0..2 |-> IF p = 0 THEN (IF 10 \div (IF st[1] = "a" THEN 1 ELSE 0) > 0 THEN "z" ELSE "z") ELSE st[p]]
I == INSTANCE FnPointLockInner WITH pc <- Bar, lk <- 1
J == INSTANCE FnPointLockFirstInner WITH pc <- Bar, lk <- 1
Init == st = [p \in 1..2 |-> "a"]
Next == \E self \in 1..2 : st' = [st EXCEPT ![self] = IF st[self] = "a" THEN "b" ELSE "a"]
ReadInv == I!IRead(1) \in {"a", "b"}
Refines == I!ISpec
RefinesFirst == J!ISpec
====
