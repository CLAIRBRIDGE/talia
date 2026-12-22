---- MODULE DomainOrder ----
Inv == \A i \in {0}, j \in {i} : TRUE
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
