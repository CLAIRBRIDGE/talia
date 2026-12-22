\* modscope case h2: a LOCAL Helper of a module that the root extends. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeH2 ----
EXTENDS ScopeH2Ext
VARIABLES x
Helper == 2
Inv == Use = 1 /\ Helper = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
