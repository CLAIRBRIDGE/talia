---- MODULE SafetyAbs ----
EXTENDS Naturals
VARIABLE a
Init == a = 0
Go == a = 0 /\ a' = 1
Next == Go \/ (a = 1 /\ a' = 1)
Spec == Init /\ [][Next]_a /\ WF_a(Go)
====
