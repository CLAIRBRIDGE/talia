\* modscope case g: two instances of one library with different substitutions. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeG ----
EXTENDS Naturals
VARIABLES x
Helper == 0
A == INSTANCE ScopeGLib WITH n <- 1
B == INSTANCE ScopeGLib WITH n <- 2
Inv == A!Use = 11 /\ B!Use = 21
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
