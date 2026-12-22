\* modscope merge-gate case gb2: cfg Len <- MyLen with a root that extends Sequences, and a module whose parameter is named Len. Talia refuses at the cfg line. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGb2 ----
EXTENDS Sequences
VARIABLES x
MyLen(s) == 5
L == INSTANCE ScopeGb2Lib
O == INSTANCE ScopeGb2Other
Inv == L!F(<<1>>) = 5 /\ Len(<<1>>) = 5 /\ O!G(1) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
