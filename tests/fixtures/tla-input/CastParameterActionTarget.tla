---- MODULE CastParameterActionTarget ----
VARIABLE x
Set(p) == (* @talia: Int *) p = 0
Init == x = 0
Next == Set(x')
Inv == x = 0
====
