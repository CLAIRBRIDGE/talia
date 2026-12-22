---- MODULE CastAroundLet ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Bool *) (LET F(p) == p IN F(1)) = 1
====
