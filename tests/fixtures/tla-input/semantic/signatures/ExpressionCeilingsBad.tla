---- MODULE ExpressionCeilingsBad ----
VARIABLE x
Id(p) == p
K(p) == 0
Control == K([]TRUE)
Bad == (x')'
Rng == [i \in []TRUE |-> TRUE]
BadK == K((UNCHANGED x)')
====
