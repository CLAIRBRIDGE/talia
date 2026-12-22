---- MODULE CastOrderLate ----
EXTENDS Integers
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
Probe(p) == p = 0 /\ (* @talia: Option(Int) *) p = 0
Init == Probe(0) /\ x = 0
Next == x' = 1
Inv == x >= 0
====
