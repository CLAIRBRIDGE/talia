---- MODULE RefusePropFair ----
\* Census TMP10: WF inside a PROPERTY. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == WF_x(Next) => <>(x = 1)
Inv == x >= 0
====
