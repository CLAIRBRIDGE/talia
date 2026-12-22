---- MODULE Round10UserSubSeq ----
EXTENDS Naturals
VARIABLE x
SubSeq(p) == x
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n)
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
