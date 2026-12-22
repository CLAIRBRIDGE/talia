---- MODULE NestedRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Abs == INSTANCE NestedAbs WITH a <- 0
Spec == Init /\ [][Next]_x
P == Abs!P
====
