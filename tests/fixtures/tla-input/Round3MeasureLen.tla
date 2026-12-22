---- MODULE Round3MeasureLen ----
EXTENDS Integers, Sequences
VARIABLE x
RECURSIVE F(_, _)
F(s, k) == IF k = 0 THEN 0 ELSE F(s, k - 1)
Init == x = 0
Next == UNCHANGED x
Inv == F(<<1>>, 2) = 0
====
