---- MODULE RefuseChooseFree ----
\* Census CH5: an unbounded CHOOSE. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == (CHOOSE n : n = 1) = 1
====
