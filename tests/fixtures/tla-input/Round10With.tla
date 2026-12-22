---- MODULE Round10With ----
VARIABLE x
M == INSTANCE Round10WithMid WITH a <- x
Init == x = 0
Next == UNCHANGED x
Inv == M!Good
====
