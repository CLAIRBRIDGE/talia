---- MODULE CastInitLetTargetControl ----
VARIABLE x
Init == LET X == x IN X = 0
Next == x' = x
Inv == x = 0
====
