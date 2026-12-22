---- MODULE CfgCons ----
\* Census CFG4 (CONSTRAINT, CfgCons.cfg) and CFG6 (VIEW, CfgView.cfg), each judged
\* by TLC: no successor of a state outside the constraint is explored; the view
\* decides which states are the same.
EXTENDS Naturals
VARIABLE x, t
Init == x = 0 /\ t = 0
Next == \/ x < 3 /\ x' = x + 1 /\ UNCHANGED t
        \/ t' = 1 - t /\ UNCHANGED x
Bound == x <= 1
Shown == x
Inv == x <= 3
====
