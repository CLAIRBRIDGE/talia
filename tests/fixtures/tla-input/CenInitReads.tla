---- MODULE CenInitReads ----
\* Census X:init-reads-state: an Init conjunct that reads a variable that Init sets.
EXTENDS Naturals
VARIABLE x, y
Init == x \in {0, 1} /\ y = x + 1
Next == x' = 1 - x /\ y' = x' + 1
Inv == y = x + 1
====
