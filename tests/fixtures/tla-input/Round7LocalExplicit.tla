---- MODULE Round7LocalExplicit ----
VARIABLES a, b
M == INSTANCE Round7LocalExplicitMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
