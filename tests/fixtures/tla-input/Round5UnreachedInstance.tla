---- MODULE Round5UnreachedInstance ----
VARIABLE x
M == INSTANCE Round5UnreachedMid
Init == x = 0
Next == UNCHANGED x
Inv == M!Inv
====
