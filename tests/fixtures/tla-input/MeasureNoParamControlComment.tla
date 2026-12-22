---- MODULE MeasureNoParamControlComment ----
EXTENDS Integers
VARIABLE x
Fixed == 1
RECURSIVE F(_)
\* @talia: decreases n
F(n) == IF n = 0 THEN 0 ELSE 1 + F(n - 1)
Init == x = 0
Next == x' = x
Inv == F(2) = 2
====
