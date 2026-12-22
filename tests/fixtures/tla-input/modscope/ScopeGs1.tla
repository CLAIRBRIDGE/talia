\* modscope merge-gate case gs1: cfg Len <-[ScopeGs1] MyLen (scoped to the root, which extends Sequences), and an instanced module whose parameter is named Len. Talia refuses at the cfg line (scoped form of a reached standard operator). TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGs1 ----
EXTENDS Naturals, Sequences
VARIABLES x
MyLen(s) == 5
L2 == INSTANCE ScopeGs1Lib
Inv == Len(<<1>>) = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
