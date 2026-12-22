---- MODULE HigherOrder ----
VARIABLE x
Use(Op(_)) == Op([]TRUE)
Link(Op(_), p) == Op(p)
Not(p) == ~p
Eq(p) == p = TRUE
Wrap(Op(_), p) == Link(Op, p)
Good == Use(Not)
Linked == Link(Not, []TRUE)
Wrapped == Wrap(Not, []TRUE)
Primed(p) == p'
Init == x = FALSE
Next == UNCHANGED x
Inv == x = FALSE
====
