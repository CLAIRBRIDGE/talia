---- MODULE OwnSet ----
\* A definition of the spec named TLCSet, with no EXTENDS TLC: it is the
\* user's operator, not TLC's; the import keeps it (merge gate B1).
EXTENDS Naturals
VARIABLE x
TLCSet(r, b) == b
Init == x = 0
Next == x' = (x + 1) % 3
Inv == TLCSet(1, x < 2)
====
