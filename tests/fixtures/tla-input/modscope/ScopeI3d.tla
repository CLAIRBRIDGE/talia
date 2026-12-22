\* modscope case i3d: a root VARIABLE Helper beside Lib's constant-level Helper. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeI3d ----
VARIABLES x, Helper
Init == x = 0 /\ Helper = 7
Next == \/ x = 0 /\ x' = 1 /\ Helper' = Helper
        \/ x = 1 /\ x' = 2 /\ Helper' = Helper
        \/ x = 2 /\ x' = 2 /\ Helper' = Helper
L == INSTANCE ScopeI3dLib
Inv == L!Use = 2
====
