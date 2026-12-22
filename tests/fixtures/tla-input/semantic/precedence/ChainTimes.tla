---- MODULE ChainTimes ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == {1} \X {2} \times {3}
ASSUME PrintT(<<"value", Use>>)
====
