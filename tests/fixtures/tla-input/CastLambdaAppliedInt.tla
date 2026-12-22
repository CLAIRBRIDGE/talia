---- MODULE CastLambdaAppliedInt ----
EXTENDS Integers
VARIABLE x
Apply(F(_)) == F(1)
Init == x = FALSE
Next == x' = ~x
Inv == Apply(LAMBDA p : (* @talia: Int *) p) = 1
====
