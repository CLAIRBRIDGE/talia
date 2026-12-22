\* modscope case k2: a root binder Len around L!F. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeK2 ----
VARIABLES x
L == INSTANCE ScopeK2Lib
Inv == \A Len \in {7} : L!F(<<1>>) = 1 /\ Len = 7
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
