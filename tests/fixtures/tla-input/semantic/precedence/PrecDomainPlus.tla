---- MODULE PrecDomainPlus ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == DOMAIN <<1>> + 1
ASSUME PrintT(<<"value", Use>>)
====
