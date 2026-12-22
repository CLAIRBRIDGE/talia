---- MODULE R ----
VARIABLE x
a == 1
M == INSTANCE Mid
Init == x = 0
Next == UNCHANGED x
Inv == M!Inv
====
