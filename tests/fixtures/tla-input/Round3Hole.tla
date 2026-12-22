---- MODULE Round3Hole ----
EXTENDS Naturals
VARIABLE x
M == INSTANCE Round3HoleMid WITH a <- x, b <- x
Init == x = 0
Next == x' = 1 - x
AInv == M!Inv
====
