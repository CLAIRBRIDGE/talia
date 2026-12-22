\* modscope case i3c: a root VARIABLE Helper beside a LOCAL state-level Helper of an extended module. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeI3c ----
EXTENDS ScopeI3cExt
VARIABLES x, Helper
Init == x = 0 /\ z = 0 /\ Helper = 7
Next == \/ x = 0 /\ x' = 1 /\ z' = z /\ Helper' = Helper
        \/ x = 1 /\ x' = 2 /\ z' = z /\ Helper' = Helper
        \/ x = 2 /\ x' = 2 /\ z' = z /\ Helper' = Helper
Inv == Use = 1
====
