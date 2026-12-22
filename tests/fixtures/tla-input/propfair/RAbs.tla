---- MODULE RAbs ----
EXTENDS Naturals
VARIABLES a, b
Init == a = b
Both == a' = 1 - a /\ b' = 1 - b
A == a' = 1 - a /\ b' = b
Spec == Init /\ [][Both]_<<a, b>> /\ WF_<<a, b>>(A)
L == <>[](ENABLED <<A>>_<<a, b>>) => []<><<A>>_<<a, b>>
====
