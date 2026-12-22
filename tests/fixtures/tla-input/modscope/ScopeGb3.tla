\* modscope merge-gate case gb3: WITH F <- G where Lib binds a name G with no call of F in its scope. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGb3 ----
EXTENDS Naturals
VARIABLES x
G(a) == a + 1
L == INSTANCE ScopeGb3Lib WITH F <- G
Inv == L!Use = 2 /\ L!Other
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
