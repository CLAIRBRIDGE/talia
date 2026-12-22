---- MODULE ChainLand ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == TRUE /\ TRUE \land FALSE
ASSUME PrintT(<<"value", Use>>)
====
