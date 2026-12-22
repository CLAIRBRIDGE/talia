---- MODULE CastFairTargetControl ----
VARIABLE x
Init == x = 0
OnlyFair == x' = 1
Next == OnlyFair
Spec == Init /\ [][Next]_x /\ WF_x(OnlyFair)
Inv == x \in {0, 1}
====
