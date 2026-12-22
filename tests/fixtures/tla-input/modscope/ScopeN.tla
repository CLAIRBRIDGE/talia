\* modscope case n: Lib's operator passed to a root higher-order operator; the root defines Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeN ----
VARIABLES x
Len(s) == 0
Apply(G(_), v) == G(v)
L == INSTANCE ScopeNLib
Inv == Apply(L!F, <<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
