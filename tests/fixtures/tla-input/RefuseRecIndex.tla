---- MODULE RefuseRecIndex ----
\* Census REC5: a record read with a string key r[f]. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
R == [a |-> 1]
Inv == R["a"] = 1
====
