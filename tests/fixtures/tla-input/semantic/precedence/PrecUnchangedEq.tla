---- MODULE PrecUnchangedEq ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x = x
====
