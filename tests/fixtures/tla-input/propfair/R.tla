---- MODULE R ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Abs == INSTANCE RAbs WITH a <- x, b <- x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == Abs!Spec
PL == Abs!L
====
