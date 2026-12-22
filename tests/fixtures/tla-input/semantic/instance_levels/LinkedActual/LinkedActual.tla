---- MODULE LinkedActual ----
VARIABLE x
K(p) == p = TRUE
I == INSTANCE LinkedActualTarget WITH Op <- K, C <- TRUE
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
