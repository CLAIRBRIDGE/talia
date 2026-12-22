\* modscope merge-gate case gb1a: a root that extends TLC and a module with its own Len (TLC reaches Sequences only by LOCAL INSTANCE). TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGb1a ----
EXTENDS Naturals, TLC, ScopeGb1aMyLen
VARIABLES x
Inv == Len(<<1>>) = 42
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
