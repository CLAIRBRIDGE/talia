---- MODULE RecursivePlacement ----
RECURSIVE F(_)
CONSTANT N
F(n) == IF n = 0 THEN 0 ELSE F(n)
VARIABLE x
Init == x = F(N)
Next == UNCHANGED x
Inv == x = 0
====
