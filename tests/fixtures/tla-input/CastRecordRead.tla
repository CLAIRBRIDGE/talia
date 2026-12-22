---- MODULE CastRecordRead ----
EXTENDS Integers
VARIABLE x
CONSTANT NoVal
\* @talia none NoVal
Init == x = FALSE
Next == x' = ~x
Inv == ((* @talia: Option([a: Int]) *) [a |-> 1]).a = 1
====
