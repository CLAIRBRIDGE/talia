---- MODULE PrecCircledPlusMinus ----
EXTENDS Naturals, TLC
a (+) b == a * b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 2 (+) 3 - 1
ASSUME PrintT(<<"value", Use>>)
====
