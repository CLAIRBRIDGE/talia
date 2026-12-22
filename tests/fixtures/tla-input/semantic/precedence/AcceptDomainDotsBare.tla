---- MODULE AcceptDomainDotsBare ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == DOMAIN <<7, 8>> .. 3
====
