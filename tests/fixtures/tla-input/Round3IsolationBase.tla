---- MODULE Round3IsolationBase ----
EXTENDS Integers, Sequences
VARIABLE x
Id(p) == p
Init == x = 0
Next == UNCHANGED x
Inv == Id(x) = 0
====
