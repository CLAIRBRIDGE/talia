---- MODULE RefuseParamInst ----
\* Census INST4: a parameterized instance I(p) == INSTANCE M. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I(Max) == INSTANCE InstHelp WITH n <- x
Inv == I(3)!Below
====
