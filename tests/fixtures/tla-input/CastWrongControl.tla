---- MODULE CastWrongControl ----
EXTENDS Integers
VARIABLE x
Init == (* @talia: Int *) 1 = 1 /\ x = FALSE
Next == x' = ~x
Inv == x \in BOOLEAN
====
