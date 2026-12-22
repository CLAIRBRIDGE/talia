---- MODULE RefuseQuantFree ----
\* Census Q2: an unbounded quantifier. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == \A n : n = n
====
