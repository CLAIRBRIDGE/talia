---- MODULE CastNextWrong ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == (* @talia: Bool *) 1 = 1 /\ x' = ~x
Inv == x \in BOOLEAN
====
