---- MODULE Round4N3Control ----
VARIABLE x
LOCAL a == x
M == INSTANCE Round4N3ControlMid
Inv == M!Inv
Init == x = 0
Next == UNCHANGED x

====
