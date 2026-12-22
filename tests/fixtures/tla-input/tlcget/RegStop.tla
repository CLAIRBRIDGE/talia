---- MODULE RegStop ----
\* The written value is still evaluated: [i \in 1..2 |-> 10 * i][3] stops TLC and Talia.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ TLCSet(1, [i \in 1..2 |-> 10 * i][x + 1])
Inv == x <= 3
====
