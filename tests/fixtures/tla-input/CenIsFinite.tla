---- MODULE CenIsFinite ----
\* Census SET9: IsFiniteSet.
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == IsFiniteSet({x, 2})
====
