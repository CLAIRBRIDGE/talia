---- MODULE CenTmp5 ----
\* Census TMP5, CFG1, CFG2: SPECIFICATION, INVARIANT, and PROPERTY []P.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == x < 3
AlwaysSmall == [](x <= 2)
====
