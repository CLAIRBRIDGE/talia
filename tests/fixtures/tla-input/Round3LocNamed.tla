---- MODULE Round3LocNamed ----
VARIABLES a, b
M == INSTANCE Round3LocNamedMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
