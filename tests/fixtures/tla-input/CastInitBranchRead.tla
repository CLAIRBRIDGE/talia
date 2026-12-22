---- MODULE CastInitBranchRead ----
VARIABLE x
Init == (x = 0 \/ x = 1) /\ (* @talia: Int *) x \in {0, 1}
Next == x' = x
Inv == x \in {0, 1}
====
