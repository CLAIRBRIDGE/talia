---- MODULE LetOrder ----
Inv == LET A == TRUE B == A IN B
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
