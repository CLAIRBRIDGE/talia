---- MODULE R ----
VARIABLE a
LOCAL INSTANCE X WITH a <- a
INSTANCE L
Init == a = 0
Next == UNCHANGED a
====
