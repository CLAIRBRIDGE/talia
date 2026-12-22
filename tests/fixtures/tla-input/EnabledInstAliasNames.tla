---- MODULE EnabledInstAliasNames ----
EXTENDS Naturals
VARIABLE x
a == x
b == x
Abs == INSTANCE EnabledInstAbs WITH a <- a, b <- b
Init == x = 0
Next == x' = 1 - x
AInv == Abs!Inv
====
