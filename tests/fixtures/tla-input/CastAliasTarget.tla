---- MODULE CastAliasTarget ----
VARIABLE x
X == x
Init == x = 0
Next == (* @talia: Int *) X' = 1
Inv == x \in {0, 1}
====
