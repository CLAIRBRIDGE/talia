\* modscope case i3b: a root VARIABLE Helper beside Lib's state-level Helper(a). TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeI3b ----
VARIABLES x, z, Helper
Init == x = 0 /\ z = 0 /\ Helper = 7
Next == \/ x = 0 /\ x' = 1 /\ z' = z /\ Helper' = Helper
        \/ x = 1 /\ x' = 2 /\ z' = z /\ Helper' = Helper
        \/ x = 2 /\ x' = 2 /\ z' = z /\ Helper' = Helper
L == INSTANCE ScopeI3bLib
Inv == L!Use = 1
====
