---- MODULE CastSubscript ----
VARIABLE x
Init == x = 0
Next == [x' = x]_(* @talia: Int *) x
Inv == x = 0
====
