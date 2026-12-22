---- MODULE Round10BoolDeclaredHelper ----
EXTENDS Naturals
VARIABLE x
\* @talia: (p: Bool) -> Bool
Flag(p) == p
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == Flag(TRUE)
====
