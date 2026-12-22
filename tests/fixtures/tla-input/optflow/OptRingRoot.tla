---- MODULE OptRingRoot ----
EXTENDS Integers
CONSTANT NULL
VARIABLE slots
R == INSTANCE OptRing WITH Values <- Int
Init == slots = [i \in 0..1 |-> NULL]
Next == \E i \in 0..1, v \in {-1, 1} : slots[i] = NULL /\ R!Write(i, v)
TypeOk == R!TypeOk
NatOk == slots \in [0 .. 1 -> Nat \cup {NULL}]
====
