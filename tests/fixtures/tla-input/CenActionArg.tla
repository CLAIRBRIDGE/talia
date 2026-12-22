---- MODULE CenActionArg ----
\* Census X:action-arg: an operator with an action argument.
EXTENDS Naturals
VARIABLE x, y
KeepY(A) == A /\ UNCHANGED y
Init == x = 0 /\ y = 0
Next == KeepY(x' = (x + 1) % 3)
Inv == y = 0
====
