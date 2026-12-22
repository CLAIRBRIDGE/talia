---- MODULE CastDiscardStop ----
VARIABLE x
Ignore(F(_), p) == p
Init == x = FALSE
Next == x' = ~x
Inv == \A n, k \in {1, 2} : Ignore(LAMBDA m : (* @talia: Int *) (CASE n = 5 -> 1), TRUE)
====
