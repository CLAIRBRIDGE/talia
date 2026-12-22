---- MODULE CenRefM ----
\* A helper module of the census fixtures.
EXTENDS Naturals
VARIABLE v
Spec == v = 0 /\ [][v' = 1 - v]_v
====
