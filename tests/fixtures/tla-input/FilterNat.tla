---------------------------- MODULE FilterNat ----------------------------
\* e \in {n \in Nat : P}: a member test of a filter over a set that Talia cannot
\* enumerate.
EXTENDS Naturals
Cap == [j \in {"a", "b"} |-> 2]
ASSUME Cap \in [{"a", "b"} -> {n \in Nat : n > 0}]
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Pos == x \in {n \in Nat : n < 3}
Odd == (x + 1) \in {n \in Nat : n % 2 = 1} \/ x % 2 = 1
==========================================================================
