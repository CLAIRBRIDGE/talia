---- MODULE ReplConstraint ----
\* A CONSTRAINT that the cfg replaces: TLC keeps the states of the target MCBound.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Bound == x < 3
MCBound == x < 1
Small == x < 5
====
