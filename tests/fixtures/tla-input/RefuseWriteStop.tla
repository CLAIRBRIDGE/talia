---- MODULE RefuseWriteStop ----
\* TLC computes the value of x' first and stops at the CASE; the import would test
\* x > 5 first and never compute it: refused.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x' = 1 - x
        \/ /\ x' = (CASE x # x -> 0)
           /\ x > 5
Small == x < 2
====
