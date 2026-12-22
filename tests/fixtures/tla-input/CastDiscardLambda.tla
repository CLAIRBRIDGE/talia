---- MODULE CastDiscardLambda ----
EXTENDS Integers
VARIABLE x
Ignore(F(_), p) == p
Init == x = 0
Next == x' = x
Inv == Ignore(LAMBDA n : (* @talia: Int *) n, 1) = 1
====
