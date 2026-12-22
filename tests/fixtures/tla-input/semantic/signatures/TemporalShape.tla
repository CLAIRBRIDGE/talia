---- MODULE TemporalShape ----
VARIABLE x
A == [UNCHANGED x]_x
B == <<UNCHANGED x>>_x
Square == [][UNCHANGED x]_x
Angle == <><<UNCHANGED x>>_x
Bounded == \A i \in {0} : []TRUE
Init == x = FALSE
Next == UNCHANGED x
Inv == x = FALSE
====
