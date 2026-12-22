---- MODULE CenEquiv ----
\* Census X:equiv: <=> and \equiv.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == ((x = 0) <=> ~(x = 1)) /\ ((x = 1) \equiv (x # 0))
====
