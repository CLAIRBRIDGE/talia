---- MODULE CastSubscriptControl ----
VARIABLE x
Init == x = 0
Next == [x' = x]_x
Inv == x = 0
====
