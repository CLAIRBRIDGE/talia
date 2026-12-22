---- MODULE RefuseWriteTwice ----
\* TLC computes the value of x' first and stops at the CASE; the second write of y
\* is a test (y' is 0 already) that is FALSE, and the import would test it first
\* and never compute x': refused.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == \/ x' = 1 - x /\ y' = y
        \/ x' = (CASE x # x -> 0) /\ y' = 0 /\ y' = 1
Small == x < 2
====
