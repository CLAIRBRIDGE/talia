---- MODULE CastUnused ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Bool *) 1 IN TRUE
====
