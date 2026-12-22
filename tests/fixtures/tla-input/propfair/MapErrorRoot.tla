---- MODULE MapErrorRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
M == IF x = 0 THEN 0 ELSE 1 \div (x-x)
Abs == INSTANCE QAbs WITH a <- M
Spec == Init /\ [][Next]_x
P == Abs!AFair
====
