---- MODULE CastBlockFunctionAfter ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
(* @talia: Map(Int, Int) *)
Value[n \in {0, 1}]
    == n + 1
Next == x' = ~x
Inv == Value[1] = 2
====
