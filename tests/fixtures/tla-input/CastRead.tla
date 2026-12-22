---- MODULE CastRead ----
EXTENDS Integers
VARIABLE x
CONSTANT NoVal
\* @talia none NoVal
Init == x = FALSE
Next == x' = ~x
Inv == ((* @talia: Option(Int) *) 1) + 1 = 2
====
