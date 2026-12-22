---- MODULE RefuseChooseStop ----
\* TLC stops at 1, the first element that holds; Talia's pick tests 2 and 3 too
\* and reaches the CASE: refused.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x >= 0 /\ (CHOOSE i \in 1..3 : i = 1 \/ (CASE i # i -> TRUE)) = 1
====
