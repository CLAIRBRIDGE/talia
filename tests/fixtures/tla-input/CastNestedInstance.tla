---- MODULE CastNestedInstance ----
VARIABLE x
I == INSTANCE CastNestedMiddle WITH v <- 0
Init == x = FALSE
Next == x' = x
Inv == I!Value = 0
====
