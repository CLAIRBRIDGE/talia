---- MODULE CastLhsInitIn ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Init == (* @talia: Option(Int) *) x \in {0}
Next == x' = 1
Inv == x \in Nat
====
