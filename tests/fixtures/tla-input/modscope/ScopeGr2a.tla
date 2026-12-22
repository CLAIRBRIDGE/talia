\* modscope merge-gate case gr2a: cfg Len <- MyLen where the root extends Naturals and defines its own Len; Lib extends Sequences. The cfg replaces the root's Len, not Lib's: L!F(<<1>>) = 1. Talia refuses at the cfg line. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGr2a ----
EXTENDS Naturals
VARIABLES x
Len(s) == 0
MyLen(s) == 5
L == INSTANCE ScopeGr2aLib
Inv == L!F(<<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
