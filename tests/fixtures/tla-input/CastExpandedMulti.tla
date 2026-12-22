---- MODULE CastExpandedMulti ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Int *) p IN F(1) = 1 /\ F(TRUE) = TRUE
====
