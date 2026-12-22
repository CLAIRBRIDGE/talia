---- MODULE CenPrimeExpr ----
\* Census ACT6: a prime on an operator and on an expression.
EXTENDS Naturals
VARIABLE x
Val == x + 1
Init == x = 0
Next == x' = (x + 1) % 4 /\ Val' # 4 /\ (x + 2)' > 1
Inv == x <= 3
====
