---- MODULE Round8G5MeasureKind ----
EXTENDS Integers, Sequences
VARIABLE x
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE 1 + F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == F(1) = 1
====
