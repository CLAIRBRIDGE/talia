---- MODULE ChainOslash ----
EXTENDS Naturals, TLC
a (/) b == a \div b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == 8 (/) 2 \oslash 2
ASSUME PrintT(<<"value", Use>>)
====
