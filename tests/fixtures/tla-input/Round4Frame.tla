---- MODULE Round4Frame ----
VARIABLE x
M == INSTANCE Round4FrameMid WITH a <- x
Inv == M!Inv
Init == x = 0
Next == UNCHANGED x

====
