\* modscope case j2: Lib2 uses Sequences' Len; Lib defines its own Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeJ2 ----
VARIABLES x
L == INSTANCE ScopeJ2Lib
Inv == L!Use = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
