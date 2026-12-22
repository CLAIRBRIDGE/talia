---- MODULE LabelParams ----
Inv == \A i \in {0} : P:: i = 0
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
