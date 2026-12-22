---- MODULE TemporalShapeBad ----
VARIABLE x
A == [UNCHANGED x]_x
B == <<UNCHANGED x>>_x
Alias == []A
AliasEv == <>B
Leads == A ~> TRUE
Mixed == (x' = x) /\ []TRUE
Bound == \A i \in {x}' : []TRUE
====
