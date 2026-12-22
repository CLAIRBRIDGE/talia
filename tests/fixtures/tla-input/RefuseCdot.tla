---- MODULE RefuseCdot ----
\* Census ACT9: the action composition \cdot. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
NextC == (x' = 1 - x) \cdot (x' = 1 - x)
Inv == x >= 0
====
