---- MODULE RefuseErrGuard ----
\* TLC tries both disjuncts of the guard before x' has a value and stops at the
\* modulo by 0; native's || would stop at the first disjunct: refused.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 5 \/ 1 % (x - x) = 0) /\ x' = 1 - x
Small == x < 2
====
