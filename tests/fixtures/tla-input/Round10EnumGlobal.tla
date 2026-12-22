---- MODULE Round10EnumGlobal ----
EXTENDS Naturals
CONSTANT Flag
VARIABLE x
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == Flag = Flag
====
