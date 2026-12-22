\* modscope merge-gate case gb1b: a LET name Len in a root that extends TLC. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGb1b ----
EXTENDS Naturals, TLC
VARIABLES x
Inv == LET Len == 5 IN Len = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
