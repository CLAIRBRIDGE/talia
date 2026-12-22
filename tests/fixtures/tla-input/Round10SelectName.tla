---- MODULE Round10SelectName ----
VARIABLE x
SelectSeq(a, b) == a /\ b
Value == TRUE
Init == x = 0
Next == UNCHANGED x
Inv == SelectSeq(TRUE, (* @talia: Bool *) Value)
====
