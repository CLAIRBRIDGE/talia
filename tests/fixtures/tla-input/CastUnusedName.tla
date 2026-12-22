---- MODULE CastUnusedName ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Int *) p IN TRUE
====
