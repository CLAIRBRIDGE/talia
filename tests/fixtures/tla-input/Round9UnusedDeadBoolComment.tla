---- MODULE Round9UnusedDeadBoolComment ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
\* @talia: decreases IF TRUE THEN FALSE ELSE Op(n)
F(Op(_), n) == IF n = 0 THEN 0 ELSE F(Op, n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
