---- MODULE EnabledInstLocal ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
LOCAL INSTANCE EnabledInstAbs WITH a <- x, b <- x
AInv == Inv
====
