---- MODULE AcceptSubsetCup ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == SUBSET {1} \cup {{5}}
ASSUME PrintT(<<"value", Use>>)
====
