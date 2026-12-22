---- MODULE Round3LocPublic ----
VARIABLES a, b
M == INSTANCE Round3LocPublicMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
