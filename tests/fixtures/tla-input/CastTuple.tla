---- MODULE CastTuple ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: (Int, Bool) *) <<1, x>> = <<1, x>>
====
