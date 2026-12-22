---- MODULE CenAct1 ----
\* Census ACT1, ACT3: Init of x = e and x \in S; Next of disjunctions, guards, writes and UNCHANGED.
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y \in {0, 1}
Up == x < 2 /\ x' = x + 1 /\ UNCHANGED y
Flip == y' = 1 - y /\ UNCHANGED x
Next == Up \/ Flip
Inv == x <= 2
====
