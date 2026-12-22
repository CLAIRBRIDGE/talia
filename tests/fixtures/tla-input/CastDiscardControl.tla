---- MODULE CastDiscardControl ----
EXTENDS Integers
VARIABLE x
Ignore(F(_), p) == 1
Init == x = FALSE
Next == x' = ~x
Inv == Ignore(LAMBDA n : n, (* @talia: Int *) 1) = 1
====
