---- MODULE CastOrderEarly ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Probe(p) == (* @talia: Option(Int) *) p = 0 /\ p = 0
Init == Probe(0) /\ x = 0
Next == x' = 1
Inv == x >= 0
====
