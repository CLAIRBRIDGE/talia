\* modscope case a3: Lib's Cardinality beside the root's own Cardinality. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeA3 ----
VARIABLES x
Cardinality(s) == 0
L == INSTANCE ScopeA3Lib
Inv == L!C({1, 2}) = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
