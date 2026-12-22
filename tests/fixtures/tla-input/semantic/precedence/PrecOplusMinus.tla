---- MODULE PrecOplusMinus ----
EXTENDS Naturals, TLC
a \oplus b == a * b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 2 \oplus 3 - 1
ASSUME PrintT(<<"value", Use>>)
====
