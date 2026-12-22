---- MODULE CastNested ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Int *) ((* @talia: Int *) 1) = 1
====
