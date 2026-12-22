---- MODULE ChainCup ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == {1} \cup {2} \union {3}
ASSUME PrintT(<<"value", Use>>)
====
