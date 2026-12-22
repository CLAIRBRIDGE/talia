---- MODULE CastDiscard ----
EXTENDS Integers
VARIABLE x
Ignore(F(_), p) == 1
Init == x = FALSE
Next == x' = ~x
Inv == Ignore(LAMBDA n : n, (* @talia: Bool *) 1) = 1
====
