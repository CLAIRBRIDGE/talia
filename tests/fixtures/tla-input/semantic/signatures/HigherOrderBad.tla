---- MODULE HigherOrderBad ----
Use(Op(_)) == Op([]TRUE)
Link(Op(_), p) == Op(p)
Eq(p) == p = TRUE
Control == Eq(TRUE)
BadMinimum == Use(Eq)
BadLink == Link(Eq, []TRUE)
====
