---- MODULE Round4PrivateLevel ----
VARIABLE x
M == INSTANCE Round4PrivateL WITH C <- x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
