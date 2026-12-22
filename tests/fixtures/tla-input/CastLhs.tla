---- MODULE CastLhs ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Init == x = 0
Next == (* @talia: Option(Int) *) x' = 1
Inv == x \in Nat
====
