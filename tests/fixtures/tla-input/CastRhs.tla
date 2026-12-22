---- MODULE CastRhs ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
\* @talia: Option(Int)
VARIABLE x
Init == x = (* @talia: Option(Int) *) 0
Next == x' = (* @talia: Option(Int) *) 1
Inv == x \in {0, 1}
====
