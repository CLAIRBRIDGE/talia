---- MODULE PrecEnabledEq ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
E == ENABLED x' = 1
====
