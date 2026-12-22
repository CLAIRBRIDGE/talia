---- MODULE Round8G4Diamond ----
VARIABLE x
M == INSTANCE Round8G4DiamondMid WITH a <- x
Init == x = 0
Next == UNCHANGED x
Inv == M!Good
====
