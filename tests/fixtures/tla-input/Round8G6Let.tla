---- MODULE Round8G6Let ----
VARIABLE x
LOCAL a == 0
D == LET I == INSTANCE Round8G6LetL IN I!Inv
Init == x = 0
Next == UNCHANGED x
Inv == D
====
