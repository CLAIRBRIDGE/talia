---- MODULE CenTmp8 ----
\* Census TMP8: []<><<A>>_v and <>[][A]_v as properties.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Often == []<><<Next>>_x
Later == <>[][Next]_x
====
