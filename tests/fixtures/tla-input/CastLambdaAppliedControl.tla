---- MODULE CastLambdaAppliedControl ----
EXTENDS Integers
VARIABLE x
Apply(F(_)) == F(1)
Init == x = FALSE
Next == x' = ~x
Inv == Apply(LAMBDA p : p) = 1
====
