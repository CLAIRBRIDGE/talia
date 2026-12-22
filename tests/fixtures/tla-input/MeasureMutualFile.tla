---- MODULE MeasureMutualFile ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_, _), G(_, _)
F(n, k) == IF k = 0 THEN 0 ELSE 1 + G(n, k - 1)
G(a, b) == F(a, b)
Init == x = 0
Next == x' = x
Inv == F(3, 2) = 2
====
