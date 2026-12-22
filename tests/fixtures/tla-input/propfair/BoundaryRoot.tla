---- MODULE BoundaryRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Go == x = 0 /\ x' = 1
Keep == x = 0
Take == x' = 0
Abs == INSTANCE BoundaryAbs WITH a <- x
Spec == Init /\ [][Go]_x
P == Abs!P
PBad == Abs!Bad
====
