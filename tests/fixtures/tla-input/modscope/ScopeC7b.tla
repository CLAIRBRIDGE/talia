\* modscope case c7b: the cfg replaces Len, which the root does not define. TLC 1.7.4 stops: the identifier Len does not appear in the specification.
---- MODULE ScopeC7b ----
VARIABLES x
MyLen(s) == 5
L == INSTANCE ScopeC7bLib
Inv == L!F(<<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
