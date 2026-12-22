---- MODULE PlainStayRoot ----
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Abs == INSTANCE PlainStayAbs WITH a <- x
Spec == Init /\ [][Next]_x
P == Abs!Inv
====
