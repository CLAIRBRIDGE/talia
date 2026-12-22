---- MODULE Round7LocalUnrelated ----
VARIABLES a, b
M == INSTANCE Round7LocalUnrelatedMid
Init == a = 0 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
