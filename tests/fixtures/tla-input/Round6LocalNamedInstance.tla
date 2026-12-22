---- MODULE Round6LocalNamedInstance ----
VARIABLES a, b
M == INSTANCE Round6LocalNamedInstanceMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
