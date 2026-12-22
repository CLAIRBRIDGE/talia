\* modscope case i: a root VARIABLE y beside Lib's constant-level y. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeI ----
VARIABLES x, y
L == INSTANCE ScopeILib
Init == x = 0 /\ y = 0
Next == \/ x = 0 /\ x' = 1 /\ y' = y
        \/ x = 1 /\ x' = 2 /\ y' = y
        \/ x = 2 /\ x' = 2 /\ y' = y
Inv == L!Use = 6
====
