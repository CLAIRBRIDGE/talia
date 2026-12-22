---- MODULE Round10BoolAnnotated ----
EXTENDS Naturals
\* @talia: Bool
VARIABLE x
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = TRUE
Next == UNCHANGED x
Inv == x
====
