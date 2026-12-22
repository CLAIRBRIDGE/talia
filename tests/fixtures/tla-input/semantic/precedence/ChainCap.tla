---- MODULE ChainCap ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == {1, 2} \cap {2, 3} \intersect {2}
ASSUME PrintT(<<"value", Use>>)
====
