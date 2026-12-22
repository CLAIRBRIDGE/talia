---- MODULE CastInitLetTarget ----
VARIABLE x
Init == LET X == x IN (* @talia: Int *) X = 0
Next == x' = x
Inv == x = 0
====
