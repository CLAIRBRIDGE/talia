\* modscope case j3: Lib reaches Sequences through an unnamed INSTANCE; the root defines Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeJ3 ----
VARIABLES x
Len(s) == 0
L == INSTANCE ScopeJ3Lib
Inv == L!Use = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
