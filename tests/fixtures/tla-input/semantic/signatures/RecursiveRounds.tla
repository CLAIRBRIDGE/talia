---- MODULE RecursiveRounds ----
VARIABLE x
RECURSIVE F(_), G(_)
F(p) == G(p)
Middle == 0
G(q) == IF TRUE THEN x ELSE F(q)
Init == x = FALSE
Next == UNCHANGED x
Inv == x = FALSE
====
