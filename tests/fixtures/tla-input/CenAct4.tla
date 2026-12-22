---- MODULE CenAct4 ----
\* Census ACT4: LET at action level.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == LET nx == (x + 1) % 3 IN x' = nx
Inv == x < 3
====
