---- MODULE Round6LocalExplicit ----
VARIABLES a, b
M == INSTANCE Round6LocalExplicitMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
