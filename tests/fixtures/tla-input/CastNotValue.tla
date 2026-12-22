---- MODULE CastNotValue ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Bool *) IF x THEN TRUE ELSE FALSE
====
