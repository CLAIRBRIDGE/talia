---- MODULE CenSet3 ----
\* Census SET3, SET5: a set image and UNION.
EXTENDS Naturals
VARIABLE s
Init == s = {0}
Next == s' = UNION {{n, (n + 1) % 3} : n \in s}
Inv == {n * 2 : n \in s} \subseteq {0, 2, 4}
====
