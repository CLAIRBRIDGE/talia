---- MODULE Round10SelectCfg ----
CONSTANT SelectSeq(_, _)
VARIABLE x
Both(a, b) == a /\ b
Init == x = 0
Next == UNCHANGED x
Inv == SelectSeq(TRUE, (* @talia: Bool *) TRUE)
====
