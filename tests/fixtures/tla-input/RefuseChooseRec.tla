---- MODULE RefuseChooseRec ----
\* Census CH3 (CHOOSE over records): two records meet the condition. Refused until 2026-11-17; now the one-element form, which stops at run time.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == (CHOOSE r \in [a : {1, 2}] : r.a > 0).a >= 1
====
