---- MODULE OwnGet ----
\* A definition of the spec named TLCGet, with no EXTENDS TLC.
EXTENDS Naturals
VARIABLE x
TLCGet(k) == k + 1
Init == x = 0
Next == x' = (x + 1) % 3
Inv == TLCGet(x) < 3
====
