---- MODULE RefuseChooseNone ----
\* The inner CHOOSE has no element that satisfies its condition. TLC's outer
\* CHOOSE takes i = 1 and never computes it; native's pick tests every i: refused.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == (CHOOSE i \in 1..3 : i = 1 \/ (CHOOSE j \in 1..2 : j > 5 + x) = 0) = 1
====
