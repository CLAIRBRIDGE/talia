---- MODULE CastNestedMiddle ----
CONSTANT v
I == INSTANCE CastNestedBase WITH T <- (* @talia: Int *) v
Value == I!Value
====
