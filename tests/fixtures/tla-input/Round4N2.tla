---- MODULE Round4N2 ----
VARIABLE x
Id(p) == p
M == INSTANCE Round4N2Lib WITH C <- Id(x)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
