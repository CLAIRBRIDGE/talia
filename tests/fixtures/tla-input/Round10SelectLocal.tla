---- MODULE Round10SelectLocal ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET SelectSeq(a, b) == a /\ b IN SelectSeq(TRUE, (* @talia: Bool *) TRUE)
====
