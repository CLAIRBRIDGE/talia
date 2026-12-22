---- MODULE RefuseWhilePlus ----
\* Census TMP16: the operator -+->. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Guar == (x >= 0) -+-> [](x >= 0)
Inv == x >= 0
====
