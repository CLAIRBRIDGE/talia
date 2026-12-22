---- MODULE Round3BodyError ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_)
F(n) == Missing + F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == F(1) = 0
====
