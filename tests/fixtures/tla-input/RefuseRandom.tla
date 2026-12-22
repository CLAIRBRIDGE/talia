---- MODULE RefuseRandom ----
\* Census TLC5: a reached RandomElement. The import refuses it (a refusal test).
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == RandomElement({0, 1}) >= 0
====
