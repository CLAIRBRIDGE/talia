\* modscope case b1d: Lib's own definition of +. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeB1d ----
VARIABLES x
L == INSTANCE ScopeB1dLib
Inv == L!Use = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
