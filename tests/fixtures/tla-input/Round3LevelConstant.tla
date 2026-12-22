---- MODULE Round3LevelConstant ----
VARIABLE x
M == INSTANCE Round3LevelPrimeLib WITH C <- 0
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
