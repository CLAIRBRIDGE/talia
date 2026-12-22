---- MODULE ChainOplusRev ----
EXTENDS Naturals, TLC
a \oplus b == a + b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 1 \oplus 2 (+) 3
ASSUME PrintT(<<"value", Use>>)
====
