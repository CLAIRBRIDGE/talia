---- MODULE ReplWrite ----
\* The cfg replaces Keep by MCKeep, which tests x > 5 after the write of x' that
\* stops: TLC computes the CASE first; native would test x > 5 first.
EXTENDS Naturals
VARIABLES x, y
Keep == y' = y
MCKeep == y' = y /\ x > 5
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x /\ y' = y
        \/ x' = (CASE x # x -> 0) /\ Keep
Small == x < 2
====
