---- MODULE MissingControl ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Bad == LET I == INSTANCE Missing IN TRUE
Inv == x = 0
====
