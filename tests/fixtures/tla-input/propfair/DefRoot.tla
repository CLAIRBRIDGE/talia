---- MODULE DefRoot ----
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Detected == x /\ ~x
Abs == INSTANCE DefAbs WITH d <- Detected
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == Abs!P
====
