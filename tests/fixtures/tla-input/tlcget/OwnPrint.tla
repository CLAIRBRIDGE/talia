---- MODULE OwnPrint ----
\* A definition of the spec named PrintT, with no EXTENDS TLC: an alternative
\* of an invariant that has its value, not TLC's TRUE.
EXTENDS Naturals
VARIABLE x
PrintT(v) == v
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 1 \/ PrintT(x < 2)
====
