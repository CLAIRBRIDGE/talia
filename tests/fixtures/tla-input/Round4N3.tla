---- MODULE Round4N3 ----
VARIABLE x
LOCAL a == x
M == INSTANCE Round4N3Mid
Inv == M!Inv
Init == x = 0
Next == UNCHANGED x

====
