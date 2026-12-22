---- MODULE RefuseEE ----
\* Census TMP13: the temporal existential \EE. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Hide == \EE y : [](y = y)
Inv == x >= 0
====
