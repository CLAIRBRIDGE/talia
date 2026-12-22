---- MODULE ExpressionCeilings ----
VARIABLE x
Id(p) == p
K(p) == 0
Ignored == K([]TRUE)
Prime(p) == p'
Unchanged(p) == UNCHANGED p
Enabled(p) == ENABLED p
Function == [i \in {0} |-> []TRUE]
Update(p, q) == [p EXCEPT ![0] = q, ![1] = @]
Init == x = FALSE
Next == UNCHANGED x
Inv == x = FALSE
====
