---- MODULE GroupRoot ----
VARIABLE v
Init == v = <<FALSE,FALSE>>
B == v' = <<~v[1], v[2]>>
Abs == INSTANCE GroupAbs
Spec == Init /\ [][B]_v /\ WF_v(B)
PA == Abs!AFair
PN == Abs!AllFair
PO == Abs!Outside
====
