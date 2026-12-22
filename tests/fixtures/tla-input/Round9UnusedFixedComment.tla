---- MODULE Round9UnusedFixedComment ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_)
\* @talia: decreases 3
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
