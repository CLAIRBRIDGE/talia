\* modscope case b: Lib and the root define Helper differently (named INSTANCE). TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeB ----
VARIABLES x
Helper == 2
L == INSTANCE ScopeBLib
Inv == L!Use = 1 /\ Helper = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
