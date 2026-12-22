---- MODULE CastInstBase ----
CONSTANT S
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == \A n \in S : (* @talia: S *) n \in S
====
