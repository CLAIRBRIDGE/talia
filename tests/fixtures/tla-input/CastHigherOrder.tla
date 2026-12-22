---- MODULE CastHigherOrder ----
EXTENDS Integers
VARIABLE x
Pick(S, P(_)) == (* @talia: Int *) (CHOOSE v \in S : P(v))
Init == x = Pick({1,2}, LAMBDA v : v > 1)
Next == x' = x
Inv == x = 2
====
