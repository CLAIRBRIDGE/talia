---- MODULE CastExpandedArithmeticControl ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == (* @talia: Int *) (p + 1) IN F(1) = 2
====
