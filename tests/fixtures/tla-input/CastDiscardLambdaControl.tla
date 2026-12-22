---- MODULE CastDiscardLambdaControl ----
EXTENDS Integers
VARIABLE x
Ignore(F(_), p) == p
Init == x = 0
Next == x' = x
Inv == Ignore(LAMBDA n : n, 1) = 1
====
