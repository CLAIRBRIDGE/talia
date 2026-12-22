---- MODULE CastConflict ----
EXTENDS Integers
VARIABLE x
One == 1
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Bool *) One = One
====
