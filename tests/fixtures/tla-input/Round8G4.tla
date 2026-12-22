---- MODULE Round8G4 ----
VARIABLE x
M == INSTANCE Round8G4Mid WITH a <- x
Init == x = 0
Next == UNCHANGED x
Inv == M!Good
====
