---- MODULE S ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Abs == INSTANCE SAbs WITH a <- x, b <- x
Spec == Init /\ [][Next]_x
AInv == Abs!Inv
====
