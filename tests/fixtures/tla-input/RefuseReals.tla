---- MODULE RefuseReals ----
\* Census MOD6: EXTENDS Reals. The import refuses it (a refusal test).
EXTENDS Naturals, Reals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x >= 0
====
