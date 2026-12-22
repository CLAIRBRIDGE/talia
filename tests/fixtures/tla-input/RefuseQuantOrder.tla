---- MODULE RefuseQuantOrder ----
\* TLC visits "zeta" first (the order in which it read the strings) and decides at
\* it; native visits "alpha" first and reaches the CASE: refused.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ (CASE s # s -> TRUE)
====
