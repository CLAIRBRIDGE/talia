\* modscope case a2: Lib's Len (EXTENDS Sequences) beside the root's own Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeA2 ----
VARIABLES x
Len(s) == 0
L == INSTANCE ScopeA2Lib
Inv == L!F(<<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
