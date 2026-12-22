---- MODULE ReplGuard ----
\* A guard read before x' has a value: the cfg replaces Guard by MCGuard, whose
\* second disjunct stops; TLC tries both disjuncts there.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Guard == x < 5 \/ x > 7
MCGuard == x < 5 \/ (CASE x # x -> TRUE)
Next == Guard /\ x' = 1 - x /\ y' = y
Small == x < 2
====
