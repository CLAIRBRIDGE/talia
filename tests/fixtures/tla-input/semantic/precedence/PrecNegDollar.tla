---- MODULE PrecNegDollar ----
EXTENDS Integers, TLC
a $ b == a + b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == - 1 $ 2
ASSUME PrintT(<<"value", Use>>)
====
