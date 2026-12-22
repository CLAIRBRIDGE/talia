---- MODULE PrecOminusTimes ----
EXTENDS Integers, TLC
a \ominus b == a - b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 5 \ominus 2 * 2
ASSUME PrintT(<<"value", Use>>)
====
