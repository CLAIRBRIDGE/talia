---- MODULE AcceptDiamondLeadsTo ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 0
Q == x = 1
Prop == <>P ~> Q
====
