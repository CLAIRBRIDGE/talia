---- MODULE CastNameUnknown ----
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Unused(p) == (* @talia: Int *) p = 1
Inv == TRUE
====
