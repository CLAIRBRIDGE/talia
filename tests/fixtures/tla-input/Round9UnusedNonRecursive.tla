---- MODULE Round9UnusedNonRecursive ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
F(Op(_), n) == n
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
