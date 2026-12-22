---- MODULE CastUnchangedControl ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x >= 0
====
