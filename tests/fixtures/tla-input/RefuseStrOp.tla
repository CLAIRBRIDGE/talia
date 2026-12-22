---- MODULE RefuseStrOp ----
\* Census STR2: an operation on a string. The import refuses it (a refusal test).
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == Len("ab") = 2
====
