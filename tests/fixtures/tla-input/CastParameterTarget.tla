---- MODULE CastParameterTarget ----
VARIABLE x
Set(p) == (* @talia: Int *) p = 0
Init == Set(x)
Next == x' = x
Inv == x = 0
====
