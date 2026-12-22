---- MODULE AcceptDomainDots ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == DOMAIN <<7, 8>> = 1 .. 2
ASSUME PrintT(<<"value", Use>>)
====
