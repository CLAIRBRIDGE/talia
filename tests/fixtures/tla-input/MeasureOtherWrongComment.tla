---- MODULE MeasureOtherWrongComment ----
EXTENDS Integers
VARIABLE x
Fixed == 1
RECURSIVE F(_, _)
\* @talia: decreases n
F(n, k) == IF k = 0 THEN 0 ELSE 1 + F(n + 1, k - 1)
Init == x = 0
Next == x' = x
Inv == F(3, 2) = 2
====
