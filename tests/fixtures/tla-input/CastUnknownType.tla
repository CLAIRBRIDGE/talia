---- MODULE CastUnknownType ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Missing *) 1 = 1
====
