---- MODULE Round3UnusedBadBody ----
EXTENDS Integers, Sequences
VARIABLE x
RECURSIVE F(_)
F(n) == IF n = 0 THEN Head(3) ELSE F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
