---- MODULE CastBlockAfter ----
EXTENDS Integers
VARIABLE x
Init == x = 0
(* @talia: (a: Int, b: Int) -> Int *)
Add(a,
    b) == a + b
Next == x < 3 /\ x' = Add(x, 1)
Inv == x >= 0
====
