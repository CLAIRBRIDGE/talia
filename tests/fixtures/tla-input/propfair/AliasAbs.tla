---- MODULE AliasAbs ----
VARIABLES a, b
Init == a = b
Both == a' = ~a /\ b' = ~b
A == a' = ~a /\ b' = b
Spec == Init /\ [][Both]_<<a,b>> /\ WF_<<a,b>>(A)
L == <>[](ENABLED <<A>>_<<a,b>>) => []<><<A>>_<<a,b>>
Inv == ~ENABLED A
====
