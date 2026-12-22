---- MODULE CastParameterTargetControl ----
VARIABLE x
Set(p) == p = 0
Init == Set(x)
Next == x' = x
Inv == x = 0
====
