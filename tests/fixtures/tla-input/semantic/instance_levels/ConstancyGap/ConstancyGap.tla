---- MODULE ConstancyGap ----
VARIABLE x
I == INSTANCE ConstancyGapTarget WITH C <- x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
