---- MODULE MeasureChangedBranchFile ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _)
F(n, k) == IF k = 0 THEN 0 ELSE IF n > k THEN 1 + F(n, k - 1) ELSE 1 + F(n - 1, k - 1)
Init == x = 0
Next == x' = x
Inv == F(3, 2) = 2
====
