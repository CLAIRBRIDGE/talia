\* modscope case c: Lib's Helper comes from a module that Lib extends. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeC ----
VARIABLES x
Helper == 2
L == INSTANCE ScopeCLib
Inv == L!Use = 1 /\ Helper = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
