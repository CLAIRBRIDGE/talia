---- MODULE CastExpandedSiblingControl ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Int *) p G == F(1) IN G = 1
====
