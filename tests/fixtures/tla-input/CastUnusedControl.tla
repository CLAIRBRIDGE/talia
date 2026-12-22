---- MODULE CastUnusedControl ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Int *) 1 IN (* @talia: Int *) 1 = 1
====
