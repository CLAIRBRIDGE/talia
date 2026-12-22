---- MODULE CenSet4 ----
\* Census SET4: SUBSET S as a set to choose from and to count.
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = {}
Next == s' \in SUBSET {1, 2}
Inv == Cardinality(SUBSET s) <= 4
====
