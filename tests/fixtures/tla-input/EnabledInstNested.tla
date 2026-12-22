---- MODULE EnabledInstNested ----
EXTENDS Naturals
VARIABLE x
Abs == INSTANCE EnabledInstWrapper WITH x <- x
Init == x = 0
Next == x' = 1 - x
AInv == Abs!Inv
====
