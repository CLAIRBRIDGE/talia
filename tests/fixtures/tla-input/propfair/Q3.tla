---- MODULE Q3 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Abs == INSTANCE Q3Abs WITH a <- 0
Spec == Init /\ [][Next]_x
PIn == Abs!AFair
====
