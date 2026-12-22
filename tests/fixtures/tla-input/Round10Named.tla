---- MODULE Round10Named ----
VARIABLE x
M == INSTANCE Round10NamedMid WITH a <- x
Init == x = 0
Next == UNCHANGED x
Inv == M!Good
====
