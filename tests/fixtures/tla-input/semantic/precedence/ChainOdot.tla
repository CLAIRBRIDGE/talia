---- MODULE ChainOdot ----
EXTENDS Naturals, TLC
a (.) b == a * b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 2 (.) 3 \odot 4
ASSUME PrintT(<<"value", Use>>)
====
