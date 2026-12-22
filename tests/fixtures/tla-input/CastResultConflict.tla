---- MODULE CastResultConflict ----
EXTENDS Integers
VARIABLE x
One == (* @talia: Bool *) TRUE
Init == x = FALSE
Next == x' = ~x
Inv == One
====
