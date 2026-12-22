---- MODULE Round6LocalExplicitMid ----
VARIABLE b
LOCAL a == b
INSTANCE Round3LocLib WITH a <- a
MInv == Inv
====
