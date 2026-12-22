---- MODULE Round3LocLet ----
VARIABLES a, b
M == INSTANCE Round3LocLetMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
