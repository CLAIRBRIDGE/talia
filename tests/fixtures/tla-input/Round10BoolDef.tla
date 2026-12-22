---- MODULE Round10BoolDef ----
EXTENDS Naturals
VARIABLE x
Flag == [k \in {} |-> k]
RECURSIVE F(_)
F(n) == IF n = 0 THEN 0 ELSE F(n - 1)
Init == x = 0
Next == UNCHANGED x
Inv == Flag = [k \in {} |-> TRUE]
====
