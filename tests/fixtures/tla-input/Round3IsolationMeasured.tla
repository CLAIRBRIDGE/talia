---- MODULE Round3IsolationMeasured ----
EXTENDS Integers, Sequences
VARIABLE x
Id(p) == p
RECURSIVE F(_, _)
F(s, k) == IF k = 0 THEN Id(TRUE) ELSE F(Tail(s), k - 1)
Init == x = 0
Next == UNCHANGED x
Inv == Id(x) = 0
====
