---- MODULE Round10Local ----
VARIABLES x, y
M == INSTANCE Round10LocalMid WITH a <- x
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
Inv == M!Pub
====
