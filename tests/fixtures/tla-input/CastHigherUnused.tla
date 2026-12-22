---- MODULE CastHigherUnused ----
EXTENDS Integers
VARIABLE x
Pick(S, P(_)) == (* @talia: Int *) (CHOOSE v \in S : P(v))
Init == x = 2
Next == x' = x
Inv == x = 2
====
