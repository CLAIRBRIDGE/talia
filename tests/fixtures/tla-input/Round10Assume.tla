---- MODULE Round10Assume ----
VARIABLE x
a == 1
M == INSTANCE Round10AssumeMid
Init == x = 0
Next == UNCHANGED x
Inv == M!Good
====
