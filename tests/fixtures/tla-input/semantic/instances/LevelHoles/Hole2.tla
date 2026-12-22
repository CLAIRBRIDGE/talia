---- MODULE Hole2 ----
EXTENDS Naturals
VARIABLE x
M == INSTANCE Hole2Mid WITH a <- x, b <- x
Init == x = 0
Next == x' = 1 - x
AInv == M!Inv
====
