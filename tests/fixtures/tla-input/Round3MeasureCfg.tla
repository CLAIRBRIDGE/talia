---- MODULE Round3MeasureCfg ----
EXTENDS Integers
CONSTANT N
VARIABLE x
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == F(2) = 0
====
