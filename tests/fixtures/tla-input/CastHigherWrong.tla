---- MODULE CastHigherWrong ----
EXTENDS Integers
VARIABLE x
Pick(S, P(_)) == (* @talia: Bool *) (CHOOSE v \in S : P(v))
Init == x = Pick({1,2}, LAMBDA v : v > 1)
Next == x' = x
Inv == TRUE
====
