---- MODULE RefuseRealDiv ----
\* Census ARI2: the real division /. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x / 1 = x
====
