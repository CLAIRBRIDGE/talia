\* modscope case m: the root uses its own Len and Lib's Sequences Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeM ----
VARIABLES x
Len(s) == 0
L == INSTANCE ScopeMLib
Inv == Len(<<1>>) = 0 /\ L!F(<<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
