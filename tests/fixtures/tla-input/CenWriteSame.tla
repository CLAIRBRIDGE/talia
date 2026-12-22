---- MODULE CenWriteSame ----
\* Census ACT7 (another shape: two writes of one variable): two actions joined by /\ that write one variable. The import reads the second write as a test.
EXTENDS Naturals
VARIABLE x
A == x' = 1 - x
B == x' = 1 - x
Init == x = 0
Next == A /\ B
Inv == x >= 0
====
