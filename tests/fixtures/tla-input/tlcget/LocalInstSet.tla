---- MODULE LocalInstSet ----
\* TLCSet of TLC through LOCAL INSTANCE TLC: TLC's own operator.
EXTENDS Naturals
LOCAL INSTANCE TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == TLCSet(1, x) /\ x < 2
====
