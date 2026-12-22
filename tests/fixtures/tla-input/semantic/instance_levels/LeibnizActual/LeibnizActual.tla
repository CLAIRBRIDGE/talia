---- MODULE LeibnizActual ----
VARIABLE x
K(p) == p
I == INSTANCE LeibnizActualTarget WITH Op <- K
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
