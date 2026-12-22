---- MODULE CastActionRead ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (* @talia: Int *) x = 0 /\ x' = 1
Inv == x >= 0
====
