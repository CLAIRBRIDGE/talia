---- MODULE CastJunction ----
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (* @talia: Int *) (TRUE /\ TRUE) /\ TRUE
====
