---- MODULE Round7LocalExplicitMid ----
VARIABLE b
LOCAL INSTANCE Round3LocExport
INSTANCE Round3LocLib WITH a <- b
MInv == Inv
====
