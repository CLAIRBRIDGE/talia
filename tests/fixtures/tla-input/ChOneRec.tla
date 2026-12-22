---- MODULE ChOneRec ----
\* A CHOOSE over records with exactly one element
\* that meets its condition.
EXTENDS Naturals
VARIABLE x
Msgs == {[t |-> "a", v |-> 1], [t |-> "b", v |-> 2]}
Init == x = 1
Next == x' = (CHOOSE m \in Msgs : m.v # x).v
Small == x \in {1, 2}
====
