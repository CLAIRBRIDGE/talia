---- MODULE CastNestedInstanceControl ----
VARIABLE x
I == INSTANCE CastNestedMiddleControl WITH v <- 0
Init == x = FALSE
Next == x' = x
Inv == I!Value = 0
====
