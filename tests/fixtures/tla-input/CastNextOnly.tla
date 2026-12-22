---- MODULE CastNextOnly ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == (* @talia: Int *) 1 = 1 /\ x' = ~x
Inv == x \in BOOLEAN
====
