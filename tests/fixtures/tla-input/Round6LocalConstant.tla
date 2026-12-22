---- MODULE Round6LocalConstant ----
VARIABLE x
a == 1
M == INSTANCE Round6LocalConstantMid
Init == x = 0
Next == UNCHANGED x
Inv == M!MInv
====
