---- MODULE Round10Select ----
VARIABLE x
SelectSeq(a, b) == a /\ b
Init == x = 0
Next == UNCHANGED x
Inv == SelectSeq(TRUE, (* @talia: Bool *) TRUE)
====
