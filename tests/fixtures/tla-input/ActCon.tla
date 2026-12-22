---- MODULE ActCon ----
\* Census CFG5 (ACTION_CONSTRAINT) and X:action-as-predicate, each judged by TLC.
\* ActCon.cfg: an ordinary action constraint. ActConAction.cfg: an action of the
\* spec (Inc) inside ACTION_CONSTRAINT.
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Inc == x' = x + 1 /\ y' = y
Flip == y' = 1 - y /\ x' = x
Next == (x < 5 /\ Inc) \/ Flip
Small == x' - x <= 1 /\ x' < 4
NoIncAfterFlip == y = 1 => ~Inc
Inv == x <= 5
====
