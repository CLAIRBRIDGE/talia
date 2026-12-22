---- MODULE RefuseAssertAct ----
\* Census TLC2: Assert inside an action. The import refuses it (a refusal test).
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
NextA == x' = 1 - x /\ Assert(x' >= 0, "low")
Inv == x >= 0
====
