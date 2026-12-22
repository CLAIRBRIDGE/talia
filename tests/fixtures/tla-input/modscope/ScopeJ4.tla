\* modscope case j4: N has LOCAL INSTANCE Sequences; M has LOCAL INSTANCE N and its own Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeJ4 ----
EXTENDS ScopeJ4M
VARIABLES x
Inv == F(<<1>>) = 100
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
