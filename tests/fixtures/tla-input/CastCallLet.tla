---- MODULE CastCallLet ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == LET F(p) == p IN (* @talia: Bool *) (F(1)) = 1
====
