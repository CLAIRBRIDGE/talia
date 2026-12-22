\* modscope merge-gate case gr2c: cfg Len <- MyLen where the root extends Naturals and TLC and names a parameter Len; Lib extends Sequences. Talia refuses at the cfg line. TLC 1.7.4 stops: the identifier Len does not appear in the specification.
---- MODULE ScopeGr2c ----
EXTENDS Naturals, TLC
VARIABLES x
G(Len) == Len
MyLen(s) == 5
L == INSTANCE ScopeGr2cLib
Inv == L!F(<<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
