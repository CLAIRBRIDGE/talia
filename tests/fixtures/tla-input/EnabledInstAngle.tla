---- MODULE EnabledInstAngle ----
EXTENDS Naturals
VARIABLE x
Abs == INSTANCE EnabledInstAngleAbs WITH a <- x, b <- x
Init == x = 0
Next == x' = 1 - x
AInv == Abs!Inv
====
