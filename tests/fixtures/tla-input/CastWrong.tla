---- MODULE CastWrong ----
EXTENDS Integers
VARIABLE x
Init == (* @talia: Bool *) 1 = 1 /\ x = FALSE
Next == x' = ~x
Inv == x \in BOOLEAN
====
