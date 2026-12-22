---- MODULE AliasRoot ----
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Abs == INSTANCE AliasAbs WITH a <- x, b <- x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == Abs!Spec
PL == Abs!L
PI == Abs!Inv
====
