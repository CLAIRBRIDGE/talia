---- MODULE CenCfg8 ----
\* Census CFG8: CHECK_DEADLOCK FALSE with a spec that stops.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x <= 2
====
