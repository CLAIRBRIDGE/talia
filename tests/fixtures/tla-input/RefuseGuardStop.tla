---- MODULE RefuseGuardStop ----
\* TLC tries both disjuncts of the guard, because y' has no value yet, and stops
\* at the CASE; Talia's || stops at x < 5: refused.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Small == x < 2
Next == (x < 5 \/ (CASE x # x -> TRUE)) /\ x' = 1 - x /\ y' = y
====
