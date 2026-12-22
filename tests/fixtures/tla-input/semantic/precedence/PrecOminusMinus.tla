---- MODULE PrecOminusMinus ----
EXTENDS Integers, TLC
a \ominus b == a - b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 5 - 3 \ominus 1
ASSUME PrintT(<<"value", Use>>)
====
