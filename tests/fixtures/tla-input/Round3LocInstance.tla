---- MODULE Round3LocInstance ----
VARIABLES a, b
M == INSTANCE Round3LocInstanceMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
