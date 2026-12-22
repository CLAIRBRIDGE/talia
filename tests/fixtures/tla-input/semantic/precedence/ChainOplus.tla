---- MODULE ChainOplus ----
EXTENDS Naturals, TLC
a (+) b == a + b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 1 (+) 2 \oplus 3
ASSUME PrintT(<<"value", Use>>)
====
