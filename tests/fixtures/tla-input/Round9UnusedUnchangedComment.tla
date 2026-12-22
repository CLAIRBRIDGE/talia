---- MODULE Round9UnusedUnchangedComment ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
\* @talia: decreases n
F(n, k) == IF k = 0 THEN 0 ELSE F(n, k - 1)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
