---- MODULE CastNonType ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: decreases x *) 1 = 1
====
