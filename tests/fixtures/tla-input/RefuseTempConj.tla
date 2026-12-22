---- MODULE RefuseTempConj ----
\* Census TMP14: a temporal conjunct of Spec that is not fairness. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
SpecT == Init /\ [][Next]_x /\ <>(x = 1)
Inv == x >= 0
====
