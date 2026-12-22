\* modscope case a5: the root's own + beside Lib's Naturals +. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeA5 ----
VARIABLES x
a + b == 5
L == INSTANCE ScopeA5Lib
Inv == L!Two = 2 /\ 1 + 1 = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
