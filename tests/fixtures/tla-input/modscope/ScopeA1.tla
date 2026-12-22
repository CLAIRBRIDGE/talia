\* modscope case a1: Lib's TLCSet (EXTENDS TLC) beside the root's own TLCSet. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeA1 ----
VARIABLES x
TLCSet(r, b) == b
L == INSTANCE ScopeA1Lib
Inv == L!Mark(x # 2)
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
