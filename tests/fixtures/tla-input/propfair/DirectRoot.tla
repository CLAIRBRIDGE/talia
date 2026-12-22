---- MODULE DirectRoot ----
\* WF written in the root module, with no instance: TMP10 stays.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
P == WF_x(Next)
====
