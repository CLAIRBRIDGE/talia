---- MODULE CastDead ----
VARIABLE x
Init == x = 0
Next == x' = x
Dead == (* @talia: Bool *) 1
Inv == x = 0
====
