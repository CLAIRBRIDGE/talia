---- MODULE CenSet1 ----
\* Census SET1, SET7, SET8: set enumeration, \in, \cup, \cap, \, \subseteq, a..b and Cardinality.
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = {1}
Next == s' = IF Cardinality(s) < 3 THEN s \cup {Cardinality(s) + 1} ELSE (s \ {3}) \cap 1..2
Inv == s \subseteq 1..3 /\ 1 \in s
====
