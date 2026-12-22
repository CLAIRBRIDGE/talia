---- MODULE GroupAbs ----
VARIABLE v
A == v' = <<v[1], ~v[2]>>
B == v' = <<~v[1], v[2]>>
Next == A \/ B
AFair == WF_v(A)
AllFair == WF_v(A \/ B)
Outside == [][B]_v /\ WF_v(A)
====
