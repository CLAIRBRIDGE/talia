---- MODULE Round8G2After ----
VARIABLE a
INSTANCE Round8G2L
LOCAL INSTANCE Round8G2Empty
Init == a = 0
Next == UNCHANGED a
====
