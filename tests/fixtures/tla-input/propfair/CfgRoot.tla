---- MODULE CfgRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Zero(k) == 0
Abs == INSTANCE CfgAbs WITH a <- 0
Spec == Init /\ [][Next]_x
P == Abs!P
====
