---- MODULE CastDiscardStopControl ----
VARIABLE x
Ignore(F(_), p) == p
Init == x = FALSE
Next == x' = ~x
Inv == \A n, k \in {1, 2} : Ignore(LAMBDA m : (CASE n = 5 -> 1), TRUE)
====
