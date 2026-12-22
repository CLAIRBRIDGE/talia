---- MODULE AcceptNegPlus ----
EXTENDS Integers, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == - 1 + 2
ASSUME PrintT(<<"value", Use>>)
====
