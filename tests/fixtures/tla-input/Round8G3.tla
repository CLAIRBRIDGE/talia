---- MODULE Round8G3 ----
VARIABLE x
a == 1
M == INSTANCE Round8G3Mid
Init == x = 0
Next == UNCHANGED x
Inv == M!Inv
====
