---- MODULE MeasureNonRecursive ----
EXTENDS Integers
VARIABLE x
F(n) == n
Init == x = 0
Next == x' = x
Inv == x = 0
Reached == F(0) = 0
====
