---- MODULE AcceptDomainCup ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == DOMAIN <<7>> \cup {5}
ASSUME PrintT(<<"value", Use>>)
====
