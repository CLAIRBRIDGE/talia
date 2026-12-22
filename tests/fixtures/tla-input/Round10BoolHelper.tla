---- MODULE Round10BoolHelper ----
EXTENDS Naturals
VARIABLE x
Flag(p) == x
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = TRUE
Next == UNCHANGED x
Inv == Flag(0)
====
