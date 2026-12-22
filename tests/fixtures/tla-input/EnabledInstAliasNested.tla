---- MODULE EnabledInstAliasNested ----
EXTENDS Naturals
VARIABLE x
Abs == INSTANCE EnabledInstAliasWrapper WITH x <- x
Init == x = 0
Next == x' = 1 - x
AInv == Abs!Inv
====
