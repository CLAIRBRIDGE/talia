---- MODULE RefuseNatEnum ----
\* Census SET12: Nat enumerated. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == \E n \in Nat : n = x
====
