---- MODULE Round3LevelIgnored ----
VARIABLE x
K(p) == 0
M == INSTANCE Round3LevelPrimeLib WITH C <- K(x)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
