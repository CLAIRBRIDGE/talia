---- MODULE CenTmp15 ----
\* Census TMP15: a quantified temporal formula.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Visits == \A p \in {0, 1} : []<>(x = p)
====
