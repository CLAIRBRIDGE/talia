---- MODULE CastCallBare ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
F(p) == p
Inv == (* @talia: Int *) F(1) = 1
====
