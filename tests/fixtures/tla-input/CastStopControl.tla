---- MODULE CastStopControl ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == \A s \in {"zeta", "alpha"} : s = "alpha" /\ (* @talia: Int *) ((IF s = "zeta" THEN [a |-> 1] ELSE [a |-> 2]).a) = 1
====
