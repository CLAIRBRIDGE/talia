---- MODULE ChainOminus ----
EXTENDS Integers, TLC
a (-) b == a - b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 10 (-) 2 \ominus 3
ASSUME PrintT(<<"value", Use>>)
====
