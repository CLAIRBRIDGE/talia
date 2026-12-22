---- MODULE RefuseOpArgShape ----
\* Census OP3 (an argument of another shape): an operator argument that is a call. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Twice(F(_), a) == F(F(a))
Inc(a) == a + 1
Pick(n) == Inc
Init == x = 0
Next == x' = 1 - x
Inv == Twice(Pick(1), x) >= 0
====
