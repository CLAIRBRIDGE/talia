---- MODULE CastLhsInit ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Init == (* @talia: Option(Int) *) x = 0
Next == x' = 1
Inv == x \in Nat
====
