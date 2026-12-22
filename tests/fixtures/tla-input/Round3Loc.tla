---- MODULE Round3Loc ----
VARIABLES a, b
M == INSTANCE Round3LocMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
AInv == M!MInv
====
