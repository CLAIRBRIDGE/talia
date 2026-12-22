---- MODULE Round3LocOperator ----
VARIABLES a, b
Op(p) == a
M == INSTANCE Round3LocOperatorMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
