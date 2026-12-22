---- MODULE SubscriptRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
LocalGo == x' = 1 - x
Abs == INSTANCE QAbs WITH a <- 0
AV == Abs!vars
Spec == Init /\ [][Next]_x
P == WF_AV(LocalGo)
====
