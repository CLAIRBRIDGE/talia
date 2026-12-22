---- MODULE EnabledInstRename ----
EXTENDS Naturals
VARIABLES x, b
Abs == INSTANCE EnabledInstAbs WITH a <- x, b <- b
Init == x = 0 /\ b = 0
Next == x' = 1 - x /\ b' = b
AInv == Abs!Inv
====
