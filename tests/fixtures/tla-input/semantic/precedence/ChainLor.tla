---- MODULE ChainLor ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == FALSE \/ FALSE \lor TRUE
ASSUME PrintT(<<"value", Use>>)
====
