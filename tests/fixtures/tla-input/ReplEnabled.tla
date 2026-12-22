---- MODULE ReplEnabled ----
\* ENABLED of an action that the cfg replaces: TLC tests the target MCUp.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x < 3 /\ x' = x + 1
MCUp == x < 1 /\ x' = x + 1
Next == Up \/ UNCHANGED x
CanUp == ENABLED Up \/ x >= 3
====
