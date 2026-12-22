---- MODULE R ----
VARIABLE x
LOCAL a == x
M == INSTANCE Mid
Init == x = 0
Next == UNCHANGED x
Inv == M!Inv
====
