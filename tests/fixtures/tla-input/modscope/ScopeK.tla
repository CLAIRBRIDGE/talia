\* modscope case k: a root binder Helper around L!Use. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeK ----
VARIABLES x
L == INSTANCE ScopeKLib
Inv == \A Helper \in {7} : L!Use = 1 /\ Helper = 7
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
