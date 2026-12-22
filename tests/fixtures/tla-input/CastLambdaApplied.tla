---- MODULE CastLambdaApplied ----
EXTENDS Integers
VARIABLE x
Apply(F(_)) == F(1)
Init == x = FALSE
Next == x' = ~x
Inv == Apply(LAMBDA p : (* @talia: Bool *) p) = TRUE
====
