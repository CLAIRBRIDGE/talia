---- MODULE CenAngle ----
\* Census X:angle-action, X:action-subscript: <<A>>_v and [A]_v inside Next.
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == \/ <<x' = (x + 1) % 3 /\ y' = y>>_x
        \/ [y' = 1 - y /\ x' = x]_y
Inv == x < 3
====
