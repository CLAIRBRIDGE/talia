---- MODULE PrecOplusTimes ----
EXTENDS Naturals, TLC
a \oplus b == a * b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 2 \oplus 3 * 2
ASSUME PrintT(<<"value", Use>>)
====
