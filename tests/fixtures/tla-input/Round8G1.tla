---- MODULE Round8G1 ----
VARIABLE a
LOCAL INSTANCE Round8G1X WITH a <- a
INSTANCE Round8G1L
Init == a = 0
Next == UNCHANGED a
====
