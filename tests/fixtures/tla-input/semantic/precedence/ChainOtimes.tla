---- MODULE ChainOtimes ----
EXTENDS Naturals, TLC
a (\X) b == a * b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 2 (\X) 3 \otimes 4
ASSUME PrintT(<<"value", Use>>)
====
