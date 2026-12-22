---- MODULE Round4UnusedMeasure ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
\* @talia: decreases IF TRUE THEN (IF n > 0 THEN n ELSE 0) ELSE Op(n)
F(Op(_), n) == IF n > 0 THEN F(Op, n - 1) ELSE 0
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
