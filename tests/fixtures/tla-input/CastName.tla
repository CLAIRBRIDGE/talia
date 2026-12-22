---- MODULE CastName ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == \A n \in {<<1, TRUE>>} : (* @talia: (Int, Bool) *) n[1] = 1
====
