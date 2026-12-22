---- MODULE CastNestedMiddleControl ----
CONSTANT v
I == INSTANCE CastNestedBase WITH T <- v
Value == I!Value
====
