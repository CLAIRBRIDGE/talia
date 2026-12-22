---- MODULE LetRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
P == LET Local == INSTANCE QAbs WITH a <- 0 IN Local!AFair
====
