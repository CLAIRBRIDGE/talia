---- MODULE CenOp1 ----
\* Census OP1, OP2, OP9: operators with and without parameters and a LET without parameters.
EXTENDS Naturals
VARIABLE x
Two == 2
Add(a, b) == a + b
Init == x = 0
Next == x' = LET s == Add(x, 1) IN s % (Two + 1)
Inv == LET top == Two IN x <= top
====
