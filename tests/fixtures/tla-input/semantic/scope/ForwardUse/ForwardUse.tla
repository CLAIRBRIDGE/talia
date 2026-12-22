---- MODULE ForwardUse ----
Unused == Later
Later == TRUE
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Unused
====
