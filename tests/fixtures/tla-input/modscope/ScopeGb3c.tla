\* modscope merge-gate case gb3c: WITH F <- G where Lib calls F inside the scope of its own bound G: refused.
---- MODULE ScopeGb3c ----
EXTENDS Naturals
VARIABLES x
G(a) == a + 1
L == INSTANCE ScopeGb3cLib WITH F <- G
Inv == L!Use
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
