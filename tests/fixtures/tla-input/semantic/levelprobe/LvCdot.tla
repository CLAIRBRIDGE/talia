---- MODULE LvCdot ----
VARIABLE x
A == x' = x
B == x' = 1
C == A \cdot B
Spec == [][C]_x
====
