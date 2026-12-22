---- MODULE CenLabel ----
\* Census X:label: a position label P0::.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == P0:: x >= 0
====
