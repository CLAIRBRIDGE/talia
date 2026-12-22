---- MODULE CenMod1 ----
\* Census MOD1 (EXTENDS Bags): EXTENDS of standard modules, Bags among them.
EXTENDS Naturals, FiniteSets, Bags
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == BagToSet(SetToBag({x, 1})) = {x, 1} /\ Cardinality({x}) = 1
====
