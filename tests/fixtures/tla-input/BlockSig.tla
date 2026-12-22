---- MODULE BlockSig ----
EXTENDS Integers
VARIABLE x
(* @talia: (a: Int, b: Int) -> Int *)
Add(a,
    b) == a + b
Init == x = 0
Next == x < 3 /\ x' = Add(x, 1)
Inv == x >= 0
====
