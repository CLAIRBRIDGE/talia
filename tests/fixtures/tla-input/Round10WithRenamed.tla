---- MODULE Round10WithRenamed ----
VARIABLES x, y
M == INSTANCE Round10WithMid WITH x <- y, a <- x
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
Inv == M!Good
====
