---- MODULE CastExpandedDiscardControl ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Int *) p Drop(q) == TRUE IN Drop((* @talia: Int *) (F(1)))
====
