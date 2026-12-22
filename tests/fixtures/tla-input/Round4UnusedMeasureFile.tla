---- MODULE Round4UnusedMeasureFile ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
F(Op(_), n) == IF n > 0 THEN F(Op, n - 1) ELSE 0
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
