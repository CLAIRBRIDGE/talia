---- MODULE CastUnchanged ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Init == x = 0
Next == UNCHANGED (* @talia: Option(Int) *) x
Inv == x >= 0
====
