---- MODULE CastExpanded ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Bool *) p IN F(1) = 1
====
