---- MODULE PrecDomainDollar ----
EXTENDS Naturals, TLC
a $ b == a
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == DOMAIN <<1>> $ 2
ASSUME PrintT(<<"value", Use>>)
====
