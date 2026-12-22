---- MODULE CastLetInst ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Bool *) (LET I == INSTANCE CastLetBase IN I!One) = 1
====
