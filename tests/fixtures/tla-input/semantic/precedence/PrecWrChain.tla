---- MODULE PrecWrChain ----
EXTENDS Naturals, TLC
a \wr b == a + b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 1 \wr 2 \wr 3
ASSUME PrintT(<<"value", Use>>)
====
