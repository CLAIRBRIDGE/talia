---- MODULE ChainLeq ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 1 <= 2 \leq 3
ASSUME PrintT(<<"value", Use>>)
====
