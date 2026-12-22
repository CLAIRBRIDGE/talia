---- MODULE RefuseWriteKeep ----
\* TLC computes the value of x' first and stops at the CASE; UNCHANGED y after the
\* write y' = 0 is a test (y is 1) that is FALSE, and the import would test it first
\* and never compute x': refused.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == \/ x' = 1 - x /\ y' = y
        \/ x' = (CASE x # x -> 0) /\ y' = 0 /\ UNCHANGED y
Small == x < 2
====
