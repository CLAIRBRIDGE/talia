\* modscope case h: a LOCAL Helper of Lib beside the root's Helper. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeH ----
VARIABLES x
Helper == 2
L == INSTANCE ScopeHLib
Inv == L!Use = 1 /\ Helper = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
