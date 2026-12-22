---- MODULE R ----
VARIABLE a
INSTANCE L
LOCAL INSTANCE Empty
Init == a = 0
Next == UNCHANGED a
====
