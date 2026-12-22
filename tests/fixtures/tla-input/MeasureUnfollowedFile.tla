---- MODULE MeasureUnfollowedFile ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
F(n, k) == IF k = 0 THEN 0 ELSE 1 + F(n, k - 1) + [i \in {0} |-> i][0]
Init == x = 0
Next == x' = x
Inv == F(3, 2) = 2
====
