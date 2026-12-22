---- MODULE CenAct7 ----
\* Census ACT7: a conjunction of two named actions that write different variables.
EXTENDS Naturals
VARIABLE x, y
IncX == x' = (x + 1) % 2
IncY == y' = (y + 1) % 3
Init == x = 0 /\ y = 0
Next == IncX /\ IncY
Inv == x < 2 /\ y < 3
====
