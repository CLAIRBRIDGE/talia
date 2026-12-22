---- MODULE RefuseAssertInv ----
\* Census TLC3: Assert outside an action. The import refuses it (a refusal test).
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == Assert(x >= 0, "low")
====
