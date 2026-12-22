---- MODULE Round7LocalUnrelatedMid ----
VARIABLES a, b
LOCAL INSTANCE Round7LocalOther WITH b <- b
INSTANCE Round3LocLib
MInv == Inv
====
